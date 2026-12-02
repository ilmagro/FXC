{-# OPTIONS --cubical-compatible --safe #-}

open import Prelude.Equality
open import Prelude.Logic

module Prelude.Dec where

data Dec {𝑎} (A : Set 𝑎) : Set 𝑎 where
  yes : A → Dec A
  no  : ¬ A → Dec A

record DecEq {𝑎} (A : Set 𝑎) : Set 𝑎 where
  field
    _≟_ : ∀ (x y : A) → Dec (x ≡ y)

open DecEq ⦃ ... ⦄ public
