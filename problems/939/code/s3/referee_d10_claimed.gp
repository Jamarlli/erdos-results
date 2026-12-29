PR = [101, 103, 107, 109, 113];
rm(G, nm) = my(f = strip(G)); f = f / content(f); for(i = 1, #PR, my(p = PR[i]); print("ROOTS ", nm, " ", p, " ", if(f * Mod(1, p) == 0, "ZERO", vecsort(lift(polrootsmod(f * Mod(1,p)))))));
