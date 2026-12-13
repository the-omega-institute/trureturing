from urllib.request import urlopen
from itertools import product
import re,sympy as s

source='https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/P48q.html'
with urlopen(source,timeout=10) as f: html=f.read().decode('latin1')
def block(k):
 text=html.split('NAME="'+k+'">',1)[1].split('<a NAME=',1)[0]
 return [int(x) for x in re.findall(r'(?<![A-Za-z])[-+]?\d+',re.sub('</?[^>]+>',' ',text))]
n=48
raw=block('GRAM')
assert len(raw)==1+n*(n+1)//2 and raw[0]==n
gram=s.zeros(n)
it=iter(raw[1:])
for i in range(n):
 for j in range(i+1):
  gram[i,j]=gram[j,i]=next(it)
gens=block('GROUP_GENERATORS')
assert gens[0]==2 and gens[1:3]==gens[n*n+3:n*n+5]==[n,n]
a=s.Matrix(n,n,gens[3:3+n*n])
b=s.Matrix(n,n,gens[n*n+5:])
ident=s.eye(n)
def isometry(mat): return mat*gram*mat.T==gram
for name,g in [('A',a),('B',b)]:
 assert isometry(g)
 p=g
 for k in range(1,99):
  if p==ident: print(name,'order',k,flush=True); break
  p=p*g
for length in range(1,9):
 winner=None
 for word in product('AB',repeat=length):
  if word.count('A')==0 and length>1: continue
  m=ident
  for char in word: m=m*(a if char=='A' else b)
  if m!=ident and m*m*m==ident and (m-ident).rank()==32:
   winner=''.join(word)
   print('Order 3 fixed rank 16 word',winner,'trace',m.trace(),'max abs',max(abs(x) for x in m),flush=True)
   print('Gram determinant',gram.det(method='domain-ge'),'positive definite',gram.is_positive_definite,flush=True)
   break
 if winner: break
