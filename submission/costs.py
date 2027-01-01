import sys,json,itertools,math
from functools import lru_cache

def shape(N,e):
    b=1<<e
    K=(N+b**3-1)//b**3
    h=3
    while math.comb(h,3)<K:h+=1
    T=[(i,j,k) for k in range(h) for j in range(k) for i in range(j)][:K]
    T[-1],T[0]=T[0],T[-1]
    assert {j for triple in T[:-1] for j in triple}==set(range(h))
    return h,b,K,T

def gate(t,a,b,M):
    return (((~a&~b) if t&1 else 0)|((~a&b) if t&2 else 0)|
            ((a&~b) if t&4 else 0)|((a&b) if t&8 else 0))&M

def columns(K):
    return [sum(((i>>j)&1)<<i for i in range(K)) for j in range((K-1).bit_length())]

def truth(inputs,G,M):
    V=list(inputs)
    for t,a,b in G:V.append(gate(t,V[a],V[b],M))
    return V

def rank_target(T,h):
    return [sum((j in tri)<<r for r,tri in enumerate(T)) for j in range(h)]

def verify_rank(T,h,G,O):
    K=len(T)
    V=truth(columns(K),G,(1<<K)-1)
    assert [V[o] for o in O]==rank_target(T,h)
    live=set(O)
    d=(K-1).bit_length()
    for i in reversed(range(len(G))):
        assert i+d in live
        live.update(G[i][1:])
    return len(G)

def mod(a,p):
    while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
    return a

@lru_cache(None)
def field(e):
    for p in range((1<<e)+1,2<<e,2):
        if all(mod(p,d) for d in range(3,1<<(1+e//2),2)):return p
    raise AssertionError

def letter_masks(h,e):
    # F(0), nucleus, F(infinity), F(1), F(X), ...
    assert h<=e+3
    p=field(e)
    yield from ([1<<(j*e+i) for i in range(e)] for j in range(3))
    for s in range(h-3):
        rows=[1<<i for i in range(e)]
        for k in (1,2):
            for t in range(e):
                word=mod(1<<(s*k+t),p)
                for i in range(e):
                    if word>>i&1:rows[i]|=1<<(k*e+t)
        yield rows

def letters(h,e):
    seen={}
    G=[];out=[]
    for rows in letter_masks(h,e):
        W=[]
        for row in rows:
            a=row&-row
            u=a.bit_length()-1
            key=a
            while row!=key:
                v=row^key
                low=v&-v
                key|=low
                if key not in seen:
                    seen[key]=3*e+len(G)
                    G.append((6,u,low.bit_length()-1))
                u=seen[key]
            W.append(u)
        out.append(W)
    return G,out

def dec(e):
    if e==1:return 0
    return (1<<e)+dec(e//2)+dec(e-e//2)

def overhead(e):
    a=e//2
    return dec(a)+dec(e-a)+(1<<a)

def pairs(tri):
    a,b,c=tri
    def color(u):return (u//2)%2 if u<4 else u%2
    if color(a)==color(b):return a,b,c
    if color(a)==color(c):return a,c,b
    return b,c,a

def npairs(N,T,b):
    P={pairs(t)[:2] for t in T[:-1]}
    assert (0,1) in P
    return len(P)*b*b

def rank_scan(T,h,G,O):
    K=len(T);M=(1<<K)-1
    d=(K-1).bit_length()
    verify_rank(T,h,G,O)
    V=truth(columns(K),G,M)
    fan=[[] for _ in V]
    for i,(_,a,b) in enumerate(G,d):
        assert 0<=a<i and 0<=b<i
        fan[a].append(i);fan[b].append(i)
    for i in range(d,len(V)):
        reach={i};q=[i]
        for u in q:
            for v in fan[u]:
                if v not in reach:reach.add(v);q.append(v)
        W=V.copy();W[i]^=M
        for u in sorted(q[1:]):
            t,a,b=G[u-d];W[u]=gate(t,W[a],W[b],M)
        obs=0
        for o in O:obs|=V[o]^W[o]
        assert 0<(obs&V[i])<obs
        for j,x in enumerate(V):
            if j not in reach:
                assert 0<((x^V[i])&obs)<obs
    return len(G)

def point(k,e,R):
    N=10**k
    h,b,K,T=shape(N,e);m=h*b
    assert e>=2 and K>=4
    U=verify_rank(T,h,*R)
    A=len(letters(h,e)[0])
    P=npairs(N,T,b)
    GA=4*(N+P)-2
    GQ=U+A+h*overhead(e)+2*m-1
    GR=3*m-1
    blocks=(N+32767)//32768
    side=list(map(str,(N,blocks,blocks,N,GA,0,m-1,m)))
    name='conic-'+str(k)+'-'+str(e)
    p=dict(id=name,n0=str(N),s1=side,s2=side,gq=str(GQ),gr=str(GR),kc='p',kp='p')
    scores=dict(W=blocks*32768+GA,S=N,C=2*m-1,L=GQ+GR,P=N)
    return p,{key:str(val) for key,val in scores.items()}

class Net:
    def __init__(self,n):
        self.n=n
        self.g=[]
    def put(self,t,a,b):
        self.g.append((t,a,b));return self.n+len(self.g)-1
    def copy(self,ins,G,O):
        wires=list(ins)
        for t,a,b in G:wires.append(self.put(t,wires[a],wires[b]))
        return [wires[o] for o in O]
    def parity(self,W,neg=False):
        assert len(W)>=2 or not neg
        z=W[0]
        for j,u in enumerate(W[1:]):z=self.put(9 if j==0 and neg else 6,z,u)
        return z
    def run(self,X,O,M):
        assert len(X)==self.n
        V=truth(X,self.g,M)
        return [V[o] for o in O]

def both(C,a,b):
    u,s=a;v,t=b
    return C.put(1<<(s*2+t),u,v),1

def decode(C,W):
    if len(W)==1:return [(W[0],0),(W[0],1)]
    i=len(W)//2
    lo=decode(C,W[:i]);hi=decode(C,W[i:])
    return [both(C,u,v) for v in hi for u in lo]

def group(C,W,f):
    i=len(W)//2
    lo=[both(C,u,(f,1)) for u in decode(C,W[:i])]
    hi=decode(C,W[i:])
    return [both(C,u,v)[0] for v in hi for u in lo]

def query(N,e,R):
    h,b,K,T=shape(N,e);m=h*b
    w=(N-1).bit_length()
    C=Net(w+m-1)
    F=C.copy(range(3*e,w),*R)
    G,O=letters(h,e)
    A=C.copy(range(3*e),G,list(itertools.chain(*O)))
    E=[]
    for j in range(h):E.extend(group(C,A[j*e:(j+1)*e],F[j]))
    Q=[C.put(6,w+j-1,E[j]) for j in range(1,m)]
    assert len(C.g)==len(R[0])+len(G)+h*overhead(e)+2*m-1
    return C,E,Q

def support(i,e,T):
    b=1<<e;p=field(e)
    x,y,z=((i>>(e*k))%(1<<e) for k in range(3))
    def val(j):
        if j<3:return (x,y,z)[j]
        s=j-3
        return mod(x^(y<<s)^(z<<(2*s)),p)
    return tuple(j*b+val(j) for j in T[i//b**3])

def answer(N,e,side):
    h,b,K,T=shape(N,e);m=h*b
    # First N inputs are literal live data wires obtained from consecutive block reads.
    C=Net(N+m-1)
    Q=list(range(N,N+m-1))
    Y=[C.parity(Q,side==1)]+Q
    sums=[[] for _ in Y];D={}
    for i in range(N):
        u,v,w=support(i,e,T)
        a,c,d=pairs((u//b,v//b,w//b))
        loc={j//b:j for j in (u,v,w)}
        pair=(loc[a],loc[c]);l=loc[d]
        if pair not in D:D[pair]=(C.put(8,Y[pair[0]],Y[pair[1]]),[])
        prod,L=D[pair]
        sums[l].append(C.put(8,i,prod))
        L.append(C.put(8,i,Y[l]))
    assert len(D)==npairs(N,T,b)
    for (u,v),(_,L) in D.items():
        d=C.parity(L)
        sums[u].append(C.put(8,d,Y[v]))
        sums[v].append(C.put(8,d,Y[u]))
    O=[C.parity(L) for L in sums]
    assert len(C.g)==4*(N+len(D))-2
    return C,O

def recon(m):
    C=Net(3*m)
    out=C.parity([C.put(8,j,C.put(6,m+j,2*m+j)) for j in range(m)])
    assert len(C.g)==3*m-1
    return C,[out]

def allbits(w):
    M=(1<<(1<<w))-1
    return M,[M//((1<<(1<<j))+1)<<(1<<j) for j in range(w)]

def tiny():
    # Rank words 00,01,10,11 omit groups 0,2,1,3 respectively.
    return 201,2,([(14,0,1),(13,0,1),(11,0,1),(7,0,1)],[2,3,4,5])

def small_case_test():
    N,e,R=tiny()
    h,b,K,T=shape(N,e);m=h*b
    rank_scan(T,h,*R)
    C,E,Q=query(N,e,R)
    A,U=answer(N,e,0);B,V=answer(N,e,1)
    H,J=recon(m)
    M,Z=allbits(m-1)
    # One column per mask, batch all valid indices.
    w=(N-1).bit_length()
    for i in range(N):
        x=[M if i>>j&1 else 0 for j in range(w)]
        y=C.run(x+Z,E+Q,M)
        S=support(i,e,T)
        expected=[M if j in S else 0 for j in range(m)]
        assert y[:m]==expected and y[m:]==[u^v for u,v in zip(Z,expected[1:])]
        D=[M if (j*j+j*19+3)%13<6 else 0 for j in range(N)]
        a=A.run(D+Z,U,M)
        b2=B.run(D+y[m:],V,M)
        assert H.run(y[:m]+a+b2,J,M)==[D[i]]
    # All basis records x all masks, each server separately.
    for C0,W,side in [(A,U,0),(B,V,1)]:
        P=M if side else 0
        for z in Z:P^=z
        q=[P]+Z
        for i in range(N):
            D=[0]*N;D[i]=M
            a=C0.run(D+Z,W,M)
            want=[0]*m
            u,v,w=support(i,e,T)
            want[u],want[v],want[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            assert a==want
    # Exhaust the reconstruction circuit on the attainable differences
    # by testing each possible target against each basis record.
    for i in range(N):
        E0=[M if j in support(i,e,T) else 0 for j in range(m)]
        r=[x^y for x,y in zip(q,E0)]
        for j in range(N):
            u,v,w=support(j,e,T)
            a=[0]*m;c=[0]*m
            a[u],a[v],a[w]=q[v]&q[w],q[u]&q[w],q[u]&q[v]
            c[u],c[v],c[w]=r[v]&r[w],r[u]&r[w],r[u]&r[v]
            assert H.run(E0+a+c,J,M)==[M if i==j else 0]
    # Recursive decoders and polynomial reduction for nontrivial field points.
    for width in (4,5,8):
        D=Net(width+1);O=group(D,list(range(width)),width)
        M0,X=allbits(width+1)
        assert D.run(X,O,M0)==[1<<((1<<width)+i) for i in range(1<<width)]
        assert len(D.g)==overhead(width)+(1<<width)
    h,e=6,3
    G,O=letters(h,e)
    X=columns(1<<(3*e))
    Y=truth(X,G,(1<<(1<<(3*e)))-1)
    for i in range(1<<(3*e)):
        for j in range(h):
            val=sum(((Y[u]>>i)&1)<<k for k,u in enumerate(O[j]))
            assert val==support(i,e,[(j,j,j)])[0]%(1<<e)
    count=0
    for k,(exp,R) in RANKS.items():
        real_h,_,_,triples=shape(10**k,exp)
        count+=rank_scan(triples,real_h,*R)
        point(k,exp,R)
    return dict(passed=True,indices=N,masks=1<<(m-1),basis_records=N,rank_gates=count)

def native_points():
    out=[]
    for k,(e,R) in RANKS.items():
        p,s=point(k,e,R)
        side=dict(zip('S R B U GA GP Cq Ca'.split(),map(int,p['s1'])))
        out.append(dict(n0=10**k,params=dict(k=k,e=e),servers=[side,side.copy()],
                        GQ=int(p['gq']),GR=int(p['gr']),kc='perfect',kp='perfect'))
    return out

def nominations():return []

def main():
    arg=json.load(sys.stdin)
    assert arg['k'] in RANKS
    if arg['mode']=='small_case_test':
        print(json.dumps(small_case_test()))
    else:
        assert arg['mode']=='size'
        pts=native_points()
        print(json.dumps([dict(point=p,scores=point(k,e,R)[1])
                          for p,(k,(e,R)) in zip(pts,RANKS.items())]))

RANKS={
23:[23,[[[4,0,1],[1,2,3],[8,8,9],[1,4,5],[1,6,7],[8,11,12],[8,10,13],[2,0,1],[8,15,9],[8,16,13],[1,0,1],[4,2,3],[8,18,19],[8,20,13],[14,17,21],[14,14,22],[8,8,19],[8,24,13],[8,0,1],[8,26,19],[8,27,13],[2,2,3],[8,15,29],[8,30,13],[14,28,31],[14,25,32],[14,23,33],[8,26,29],[8,35,13],[8,2,3],[8,8,37],[8,38,13],[8,18,9],[4,4,5],[8,41,12],[8,40,42],[14,39,43],[14,36,44],[8,20,42],[8,24,42],[8,27,42],[14,47,48],[14,46,49],[14,45,50],[14,34,51],[8,30,42],[8,15,37],[8,54,42],[8,26,9],[2,4,5],[8,57,12],[8,56,58],[14,55,59],[14,53,60],[8,20,58],[8,15,19],[8,63,58],[8,8,29],[8,65,58],[14,64,66],[14,62,67],[14,61,68],[8,38,58],[8,4,5],[8,71,12],[8,16,72],[8,18,29],[8,74,72],[14,73,75],[14,70,76],[8,65,72],[8,35,72],[8,54,72],[14,79,80],[14,78,81],[14,77,82],[14,69,83],[14,52,84],[8,11,6],[8,16,86],[8,27,86],[8,38,86],[14,88,89],[14,87,90],[8,41,6],[8,20,92],[8,24,92],[8,27,92],[14,94,95],[14,93,96],[14,91,97],[8,30,92],[8,54,92],[8,57,6],[8,56,101],[14,100,102],[14,99,103],[8,65,101],[8,71,6],[8,40,106],[8,74,106],[14,107,108],[14,105,109],[14,104,110],[14,98,111],[8,65,106],[8,35,106],[8,54,106],[14,114,115],[14,113,116],[8,11,7],[8,16,118],[8,27,118],[8,38,118],[14,120,121],[14,119,122],[14,117,123],[8,41,7],[8,20,125],[8,18,37],[8,127,125],[8,57,7],[8,24,129],[14,128,130],[14,126,131],[8,63,129],[8,74,129],[8,65,129],[14,134,135],[14,133,136],[14,132,137],[14,124,138],[14,112,139],[14,85,140],[8,40,13],[8,56,13],[14,14,143],[14,142,144],[8,63,13],[8,74,13],[14,146,147],[14,21,148],[14,145,149],[8,127,13],[8,54,13],[14,151,152],[14,31,153],[8,10,42],[8,63,42],[14,46,156],[14,155,157],[14,154,158],[14,150,159],[8,74,42],[8,35,42],[8,26,37],[8,163,42],[14,162,164],[14,161,165],[8,24,58],[8,27,58],[14,167,168],[14,59,169],[14,166,170],[8,30,58],[8,54,58],[8,56,72],[14,173,174],[14,172,175],[8,30,72],[8,127,72],[14,177,178],[14,75,179],[14,176,180],[14,171,181],[14,160,182],[8,163,72],[8,56,86],[8,74,86],[14,185,186],[14,184,187],[8,54,86],[8,63,92],[14,93,190],[14,189,191],[14,188,192],[8,74,92],[8,35,92],[8,163,92],[14,195,196],[14,194,197],[8,20,101],[8,30,101],[8,10,106],[14,200,201],[14,199,202],[14,198,203],[14,193,204],[8,30,106],[8,127,106],[14,206,207],[14,108,208],[8,163,106],[8,56,118],[8,74,118],[14,211,212],[14,210,213],[14,209,214],[8,54,118],[8,24,125],[8,38,125],[14,217,218],[14,216,219],[8,27,129],[14,221,135],[14,130,222],[14,220,223],[14,215,224],[14,205,225],[14,183,226],[14,17,143],[8,65,13],[14,146,229],[14,25,230],[14,228,231],[8,163,13],[14,151,233],[14,36,234],[8,16,42],[14,47,156],[14,236,237],[14,235,238],[14,232,239],[8,65,42],[8,127,42],[8,40,58],[14,242,243],[14,241,244],[8,74,58],[14,167,246],[14,62,247],[14,245,248],[8,35,58],[8,163,58],[8,20,72],[14,251,252],[14,250,253],[8,38,72],[14,177,255],[14,78,256],[14,254,257],[14,249,258],[14,240,259],[8,40,86],[8,20,86],[8,65,86],[14,262,263],[14,261,264],[8,163,86],[14,94,190],[14,266,267],[14,265,268],[8,65,92],[8,127,92],[8,40,101],[14,271,272],[14,270,273],[8,24,101],[8,35,101],[8,16,106],[14,276,277],[14,275,278],[14,274,279],[14,269,280],[8,38,106],[14,206,282],[14,113,283],[8,40,118],[8,20,118],[8,65,118],[14,286,287],[14,285,288],[14,284,289],[8,163,118],[8,63,125],[8,54,125],[14,292,293],[14,291,294],[14,133,222],[14,295,296],[14,290,297],[14,281,298],[14,260,299],[14,17,28],[14,145,301],[14,229,39],[14,147,303],[8,56,42],[14,233,305],[14,152,306],[14,304,307],[14,302,308],[14,161,241],[14,48,310],[8,38,42],[8,10,58],[14,313,64],[14,312,314],[14,311,315],[8,127,58],[14,246,317],[14,168,318],[8,40,72],[8,24,72],[14,321,79],[14,320,322],[14,319,323],[14,316,324],[14,309,325],[8,10,86],[14,255,327],[14,178,328],[8,24,86],[8,30,86],[8,40,92],[14,331,332],[14,330,333],[14,329,334],[14,194,270],[14,95,336],[8,38,92],[8,10,101],[8,63,101],[14,339,340],[14,338,341],[14,337,342],[14,335,343],[8,127,101],[8,56,106],[14,346,114],[14,345,347],[8,10,118],[14,282,349],[14,207,350],[14,348,351],[8,24,118],[8,30,118],[8,40,125],[14,354,355],[14,353,356],[8,27,125],[8,163,125],[14,359,134],[14,358,360],[14,357,361],[14,352,362],[14,344,363],[14,326,364],[14,21,25],[14,28,147],[14,146,367],[14,366,368],[14,43,155],[14,229,370],[14,305,53],[14,236,372],[14,371,373],[14,369,374],[14,162,242],[8,16,58],[14,377,66],[14,312,378],[14,376,379],[14,250,317],[14,172,381],[8,10,72],[8,63,72],[14,384,80],[14,383,385],[14,382,386],[14,380,387],[14,375,388],[14,184,261],[8,63,86],[8,35,86],[14,391,392],[14,327,393],[14,390,394],[8,10,92],[14,99,195],[14,396,397],[8,16,101],[14,338,399],[14,271,400],[14,398,401],[14,395,402],[8,27,101],[8,38,101],[8,20,106],[14,405,406],[14,404,407],[14,210,285],[14,115,409],[14,408,410],[8,63,118],[8,35,118],[14,412,413],[14,349,414],[8,10,125],[8,74,125],[8,40,129],[14,417,418],[14,416,419],[14,415,420],[14,411,421],[14,403,422],[14,389,423],[14,31,36],[14,39,152],[14,151,426],[14,425,427],[14,233,370],[14,305,55],[14,236,430],[14,429,431],[14,428,432],[14,164,243],[14,377,70],[14,313,435],[14,434,436],[14,251,320],[14,173,438],[8,27,72],[14,440,87],[14,383,441],[14,439,442],[14,437,443],[14,433,444],[14,185,262],[8,127,86],[14,391,447],[14,330,448],[14,446,449],[8,16,92],[14,100,196],[14,451,452],[14,339,399],[14,272,454],[14,453,455],[14,450,456],[8,74,101],[8,54,101],[8,24,106],[14,459,460],[14,458,461],[14,211,286],[14,119,463],[14,462,464],[8,127,118],[14,412,466],[14,353,467],[8,16,125],[8,65,125],[8,10,129],[14,470,471],[14,469,472],[14,468,473],[14,465,474],[14,457,475],[14,445,476],[14,156,161],[14,50,478],[14,53,162],[14,241,480],[14,312,55],[14,242,482],[14,481,483],[14,479,484],[14,377,73],[14,313,486],[14,434,487],[14,252,321],[14,174,489],[14,440,88],[14,384,491],[14,490,492],[14,488,493],[14,485,494],[14,263,331],[14,186,496],[14,392,447],[14,497,498],[8,56,92],[14,102,199],[14,500,501],[14,340,404],[14,275,503],[14,502,504],[14,499,505],[8,163,101],[8,63,106],[14,507,508],[14,458,509],[14,287,354],[14,212,511],[14,120,512],[14,510,513],[14,413,466],[8,56,125],[8,30,125],[8,16,129],[14,517,518],[14,516,519],[14,515,520],[14,514,521],[14,506,522],[14,495,523],[14,59,62],[14,64,168],[14,167,526],[14,525,527],[14,66,172],[14,246,529],[14,317,70],[14,250,531],[14,530,532],[14,528,533],[14,383,73],[14,439,535],[14,440,89],[14,384,537],[14,490,538],[14,536,539],[14,534,540],[14,189,266],[14,396,451],[14,332,543],[14,542,544],[14,500,105],[14,200,276],[14,405,459],[14,345,548],[14,547,549],[14,546,550],[14,545,551],[8,27,106],[14,507,553],[14,216,291],[14,121,555],[14,554,556],[14,416,469],[14,355,558],[8,35,125],[8,56,129],[14,560,561],[14,516,562],[14,559,563],[14,557,564],[14,552,565],[14,541,566],[14,75,78],[14,79,178],[14,177,569],[14,568,570],[14,80,184],[14,255,572],[14,573,86],[14,571,574],[14,107,201],[14,500,576],[14,346,406],[14,277,578],[14,577,579],[14,545,580],[14,508,553],[14,460,582],[14,217,292],[14,126,584],[14,583,585],[14,417,470],[14,358,587],[8,20,129],[14,560,589],[14,517,590],[14,588,591],[14,586,592],[14,581,593],[14,575,594],[14,190,194],[14,97,596],[14,270,397],[14,338,100],[14,271,599],[14,598,600],[14,597,601],[14,196,101],[14,602,603],[14,576,579],[14,218,293],[14,128,606],[14,583,607],[14,418,471],[14,359,609],[14,561,589],[14,518,611],[14,610,612],[14,608,613],[14,605,614],[14,604,615],[14,108,113],[14,114,207],[14,206,618],[14,617,619],[14,282,410],[14,621,118],[14,620,622],[14,125,613],[14,623,624],[14,142,130],[14,221,134],[14,133,627],[14,626,628]],[141,227,300,365,424,477,524,567,595,616,625,629]]]}

if __name__=="__main__":main()
