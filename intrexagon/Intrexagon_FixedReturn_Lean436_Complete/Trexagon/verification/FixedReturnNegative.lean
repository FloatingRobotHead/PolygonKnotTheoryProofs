import Intrexagon.FixedReturn

-- This intentionally invalid proof must fail with a type mismatch.
-- It is a verifier control, excluded from the package's build targets.
example : False := True.intro
