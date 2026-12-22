import Lake
open Lake DSL

package «fnz-min-generators» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "dec5b2b780537b6eaf7f5e5f000c12f7387fb24d"

-- The formalisation of arXiv:2608.31103, for the theorem that <a,b>+ is a positive cone.
require «fnz-positive-cones» from git
  "https://github.com/homeowmorphism/finitely-generated-positive-cones-in-fnz.git" @
  "20bfd7cb2abb773f2426af11cd0217b415f7497b"

-- The minimum for the cone on F_2 x Z (rank written 2n with n = 1).
lean_lib F2ZPositiveCone where

-- The n+2 generators of the restricted cone, for every even rank (written 2n).
lean_lib F2nZPositiveCone where

-- FnZMinGenerators.Challenge and FnZMinGenerators.Solution are the Comparator modules.
-- The library root does not import them: Challenge deliberately contains proof holes.
@[default_target]
lean_lib FnZMinGenerators where
