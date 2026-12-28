import sys; sys.path.insert(0,__file__.rsplit('/',1)[0]); from rcheck import load_conf, analyse
n,t,c=load_conf('data/a2000_s5.txt'); n2=int(open('data/a2000_s5_n.txt').read())
print('same n:', n==n2, 'n+t <', 'M')
for d in (1,-1,7919,2000):
    print('shift',d, analyse(n2+d,2000)[0]['f'])
