"""No AME(15,3): independent, integer-only expansion of a third moment witness."""
from math import comb
from fractions import Fraction
from collections import defaultdict, Counter
import json

# (a,b,d,h,i, coefficient); see accompanying paper.
U = [(1,14,0,0,0,23160), (0,13,1,0,0,511168),
     (1,12,0,2,1,139048), (0,11,1,2,1,3682224),
     (0,12,0,3,0,1511328), (0,10,1,3,0,53941888),
     (1,10,0,4,2,344344), (0,9,1,4,2,5205200),
     (1,9,0,5,1,2602600), (0,8,1,5,1,30654624),
     (0,9,0,6,0,50618568), (0,7,0,8,1,10100376)]
M = [(0,3,0,12,5,8078616), (0,1,1,12,6,17671446),
     (0,2,0,13,6,2677374), (1,0,0,14,7,244215)]

# Homogeneous six-variable polynomials of total degree at most 15.
# Each monomial has six exponents < 16. No carry can occur.
class Poly(dict):
    def __add__(f,g):
        h=Poly(f)
        for k,w in g.items():
            h[k]=h.get(k,0)+w
            if not h[k]: del h[k]
        return h
    def __rmul__(f,k):
        return Poly({a:k*b for a,b in f.items() if b*k})
    def __sub__(f,g):
        return f+(-1)*g
    def __mul__(f,g):
        h=defaultdict(int)
        for i,a in f.items():
            for j,b in g.items():
                h[i+j]+=a*b
        return Poly({k:w for k,w in h.items() if w})
    def __pow__(f,n):
        assert n>=0
        h=one
        for _ in range(n): h=h*f
        return h

one=Poly({0:1})
x,y,z,r,s,t=[Poly({16**j:1}) for j in range(6)]
X=x+y+z
Y=r+s+t
def disc(a,b,c):
    return a*a+b*b+c*c-a*b-b*c-a*c

D=disc(x,y,z)
E=disc(r,s,t)
W=(2*x-y-z)*(2*y-x-z)*(2*z-x-y)   # twice Re (x+omega*y+omega^2*z)^3
Z={0:2*one, 3:W, 6:W*W-2*D**3}

def diagonal(h,i,L,R):
    assert 2*i<=h
    return comb(h,i)*sum((comb(i,j)*comb(h-i,i-j)*(L**j)*(R**(i-j))
                            for j in range(i+1)), Poly())

def ordinary(a,b,d,h,i):
    return ((X+Y)**a*(X-Y)**b*(D-E)**d) * (Z[h-2*i]*diagonal(h,i,D,E))

def mixed(a,b,d,h,i):
    P=4*(x+r)-(s+t)-(y+z)
    Q=2*(x-r)-(s+t)+(y+z)
    return 2*(P**a)*(Q**b)*(s*t-y*z)**d*(s**(h-2*i))*diagonal(h,i,s*t,y*z)

def unpack(k):
    assert 0<=k<16**6
    return tuple((k//16**i)%16 for i in range(6))

def orbit_sum(F):
    out=Counter()
    for k,u in F.items():
        e=unpack(k)
        assert sum(e)==15
        A,B=sorted((tuple(sorted(e[:3])),tuple(sorted(e[3:]))))
        out[A+B]+=u
    return out

def check():
    F=Poly()
    for block,terms in [(ordinary,U),(mixed,M)]:
        for a,b,d,h,i,w in terms:
            assert a+b+2*d+h==15 and w>0
            F=F+w*block(a,b,d,h,i)
    T=orbit_sum(F)
    O=orbit_sum((X+Y)**15)
    assert set(T)<=set(O)
    rem={};classes=Counter()
    for k in O:
        a,b,c,d,e,f=k
        if c+f<8:
            assert T[k]==0, (k,T[k])
            classes["undetermined"]+=1
        else:
            power=max(c-a-b,f-d-e)
            assert 1<=power<=15
            classes["known"]+=1
            rem[power]=rem.get(power,0)+T[k]
    z=sum(rem[e]*3**e for e in rem)
    than=sum(abs(w) for k,w in T.items() if k[-1]<15)
    assert classes == {"known":377,"undetermined":71}
    assert z==-2*7628815872 and than==19014650869226976
    bound=Fraction(-z, 2*than*3**15)
    assert bound==Fraction(12112,433177515114577047)
    return dict(terms=[len(U),len(M)],nonzero_monomials=len(F),
                orbits=classes,weighted_residual_by_power=dict(sorted(rem.items())),
                scaled_contradiction=z, contradiction=str(Fraction(z,3**15)),
                absolute_sum_excluding_identity=than, trace_norm_lower_bound=str(bound))

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
