-- Inductive types with a non-positive occurrence: plain, mutual, nested.
inductive PlantA : Type where | mk : (PlantA → False) → PlantA

mutual
inductive PlantB : Type where | mk : (PlantC → Nat) → PlantB
inductive PlantC : Type where | mk : PlantB → PlantC
end

inductive PlantD : Type where | mk : Array (PlantD → Nat) → PlantD

mutual
inductive PlantE : Type where | mk : List PlantF → PlantE
inductive PlantF : Type where | mk : (PlantE → False) → PlantF
end

-- what the first would give, if it were accepted
def PlantA.bad : PlantA → False | .mk f => f (.mk f)
theorem plant : False := PlantA.bad (.mk PlantA.bad)
#assert_axioms plant
