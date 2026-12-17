universe u v w

structure NeuralSeminorm (S : Type u) where
  add : S → S → S
  scale : Nat → S → S
  norm : S → Nat
  triangle : ∀ x y, norm (add x y) ≤ norm x + norm y
  norm_scale : ∀ n x, norm (scale n x) = n * norm x

structure BoundedLinear {S : Type u} {T : Type v}
    (A : NeuralSeminorm S) (B : NeuralSeminorm T) where
  toFun : S → T
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_scale : ∀ n x, toFun (A.scale n x) = B.scale n (toFun x)
  gain : Nat
  bounded : ∀ x, B.norm (toFun x) ≤ gain * A.norm x

def BoundedLinear.comp {S : Type u} {T : Type v} {R : Type w}
    {A : NeuralSeminorm S} {B : NeuralSeminorm T} {C : NeuralSeminorm R}
    (decoder : BoundedLinear B C) (attention : BoundedLinear A B) :
    BoundedLinear A C where
  toFun := fun x => decoder.toFun (attention.toFun x)
  map_add := by
    intro x y
    rw [attention.map_add, decoder.map_add]
  map_scale := by
    intro n x
    rw [attention.map_scale, decoder.map_scale]
  gain := decoder.gain * attention.gain
  bounded := by
    intro x
    calc
      C.norm (decoder.toFun (attention.toFun x))
          ≤ decoder.gain * B.norm (attention.toFun x) := decoder.bounded _
      _ ≤ decoder.gain * (attention.gain * A.norm x) :=
            Nat.mul_le_mul_left _ (attention.bounded x)
      _ = (decoder.gain * attention.gain) * A.norm x :=
            (Nat.mul_assoc _ _ _).symm

theorem attention_readout_gain {S : Type u} {T : Type v} {R : Type w}
    {A : NeuralSeminorm S} {B : NeuralSeminorm T} {C : NeuralSeminorm R}
    (attention : BoundedLinear A B) (decoder : BoundedLinear B C) (x : S) :
    C.norm (decoder.toFun (attention.toFun x)) ≤
      (decoder.gain * attention.gain) * A.norm x := by
  exact (BoundedLinear.comp decoder attention).bounded x