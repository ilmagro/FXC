{-# OPTIONS --cubical-compatible --safe #-}

open import Agda.Builtin.Equality
open import Prelude.Dec
open import Prelude.Equality
open import Prelude.List
open import Prelude.Logic
open import Prelude.Nat
open import Prelude.Vec

module Examples.Gossip where

data ExampleConstructor : Set where
  False True : ExampleConstructor

data ExampleDeviceId : Set where
  δ₀ δ₁ : ExampleDeviceId

data ExampleOperator : Set where
  or pair : ExampleOperator

data ExampleSensor : Set where
  buttonPressed : ExampleSensor

ExampleVar : Set
ExampleVar = ℕ

open import Syntax ExampleConstructor ExampleDeviceId ExampleOperator ExampleSensor ExampleVar freshℕ freshℕ-∉

v-gossipEver : ExampleVar
v-gossipEver = 0

v-event : ExampleVar
v-event = 1

v-n : ExampleVar
v-n = 2

{-
    def gossipEver(event) {
      exchange(False, (n) => retsend nfold(or, n, self(n) or event))
    }
-}

gossipEver : Expr → Expr
gossipEver body = def v-gossipEver
                      ⦅ v-event ∷ [] ⦆
                      (l (b exchange) ∙ (l (c False []) ∷
                                         ((v-n ∷ []) ⇒
                                         let rs = l (b nfold) ∙
                                                  (l (b (op or)) ∷
                                                   ` v-n ∷
                                                   (l (b (op or)) ∙ (l (b self) ∙ (` v-n ∷ []) ∷ ` v-event ∷ [])) ∷
                                                   [])
                                         in l (b (op pair)) ∙ (rs ∷ rs ∷ [])) ∷
                                        [])) ⨾
                      body

gossipProgram : Expr
gossipProgram = gossipEver (` v-gossipEver ∙ (l (b (sensor buttonPressed)) ∙ [] ∷ []))

gossipProgram-FV-empty : FV gossipProgram ≡ []
gossipProgram-FV-empty = refl

gossipProgram-closed : [] ⊢ gossipProgram closed
gossipProgram-closed = FV→closed λ ()
