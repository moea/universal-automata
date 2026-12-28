# Reconstruct program station counts from the tag compiler and queue writer.
# Entries are write bit, direction and successor, indexed by 2*i+b.
table='0R1 1R0 1R2 1R0 0L6 0L4 0L5 1L4 1R0 1L3 1L3 1L3 0L7 1L6 1L8 1L6 0R0 1L9 1L10 * 0R11 1R13 0R12 1R11 0L1 1R11 0L2 0R14 0R13 1R13'.split()
def prod(p):
    if p>=151:return []
    if p==0:return [0,0]
    i,k=divmod(p-1,10)
    h=1+10*i
    if k<3:return [h+7+k,h+4+k]
    if k==3:return [h+2,h+2]
    b,c=divmod(k-4,3)
    tr=table[2*i+b]
    if tr=='*':return [h+8] if b and c==0 else []
    w,j=int(tr[0]),1+10*int(tr[2:])
    if tr[1]=='R':
        return [[j]*(2-b)+[j+1]*(2*w),[j+1]*4,[j+2]][c]
    return [[j+3]*(2*w)+[j]*(2-b),[j+1],[j+2]*4][c]
def word(p):
    a=prod(p)
    n=1+23*(4-len(a))
    out=''.join('0'*x+'1'+'0'*(197-x) for x in a)+('1'*max(n-47,0)).zfill(198)+('1'*min(n,47)).zfill(198)
    assert len(out)+9*out.count('1')==1233 and out[-1]=='1'
    return out
def cost(p):
    delta=8; cnt=0
    for i,x in enumerate(word(p)):
        sub=(1242 if i==0 else 1241-6-delta)-(1 if x=='0' else 4)
        assert sub==0 or sub>=3
        cnt+=sub//3+2
        delta+=1 if x=='0' else 10
    assert delta==1241
    return cnt
C=sum(map(cost,range(396)))
D=sum(map(cost,range(98)))
print('period, offset, production',C,D,prod(98))
print('scale step',4*C*(2**24),'offset',-4*D*(2**24))
print('exchanges',[(n,sum((1-((n>>((6 if j<6 else 0)+[5,4,2,3,1,0][j%6]))&1))<<j for j in range(12))) for n in (2708,2716,2740,2748,2772,2780,2804,2812,3164)])
assert (C,D)==(56897671,20829431)
assert table[2*9+1]=='*' and table.count('*')==1
assert prod(98)==[99]
assert word(98)=='0'*99+'1'+'0'*273+'1'*23+'0'*151+'1'*47
assert cost(98)==165819
assert all(98 not in prod(i) for i in range(396) if i!=91)
# Westbound canonical train B_n, raw R_n, uniform return, read command Y.
# Test both endpoints in the empty gap. Position 1 of a nibble is its 4's bit.
def hit(w):
    return any(w[i]=='1' and w[i+9996]=='1' for i in range(len(w)-9996))
for n in range(1,1251):
    b='ddd'.join(['11d11']*n)
    assert hit(b)==(n==1250)
    if n<=1231: assert not hit('1dddddd'+b)
    assert not hit('11d'+'1'*(4*n-2)) and not hit('1'*(4*n))
assert not hit('11ddd11d'+'1'*(4*1241-6))
assert all((13^(8*a)^b)&4 for a in range(2) for b in range(2))
print('Checked all canonical west amplitudes, raw/short masks and east digit types.')
