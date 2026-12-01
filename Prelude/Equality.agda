{-# OPTIONS --cubical-compatible --safe #-}

module Prelude.Equality where

open import Agda.Builtin.Equality public

sym : ∀ {𝑎} {A : Set 𝑎} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

subst : ∀ {𝑎 𝑝} {A : Set 𝑎} (P : A → Set 𝑝) {x y : A} → x ≡ y → P x → P y
subst P refl px = px
