//! What the verifier computes on: [`E`] itself, or, for a zk-mode proof, [`Sym`], which records the computation over
//! the hidden values (`doc/zk-mode.md`, "The record"). The protocol's functions that touch a value the prover sends
//! are generic over [`Value`]; challenges, weights and everything else the verifier derives stay in [`E`].

use crate::VerifierError;
use crate::field::E;
use crate::layout::Table;
use crate::zk::guest::GuestValue;
use crate::zk::record::Sym;
use std::fmt::Debug;
use std::iter::{Product, Sum};
use std::ops::{Add, AddAssign, Mul, MulAssign};

pub trait Value:
    Copy
    + Debug
    + Add<Output = Self>
    + AddAssign
    + Mul<Output = Self>
    + MulAssign
    + Mul<E, Output = Self>
    + Sum
    + Product
    + From<E>
{
    fn square(self) -> Self;
    /// The check `left == right`: compared in [`E`], a row of the record for [`Sym`].
    fn require_eq(left: Self, right: Self, error: VerifierError) -> Result<(), VerifierError>;
    /// The check `self != 0`: compared in [`E`], an inverse and its row for [`Sym`].
    fn require_nonzero(self, error: VerifierError) -> Result<(), VerifierError>;
    /// The value a scalar `sent` stands for: itself, or the sent value plus its key, the `key`-th, if hidden.
    fn read(sent: E, key: Option<usize>) -> Self;
    /// The table's constraints at its columns' values.
    fn constraints(table: &Table, columns: &[Self]) -> Vec<Self>;
    /// Its value, when public.
    fn public(self) -> Option<E>;
}

impl Value for E {
    fn square(self) -> Self {
        E::square(self)
    }

    fn require_eq(left: Self, right: Self, error: VerifierError) -> Result<(), VerifierError> {
        crate::require(left == right, error)
    }

    fn require_nonzero(self, error: VerifierError) -> Result<(), VerifierError> {
        crate::require(self != E::ZERO, error)
    }

    fn read(sent: E, _key: Option<usize>) -> Self {
        sent
    }

    fn constraints(table: &Table, columns: &[Self]) -> Vec<Self> {
        (table.constraints)(columns)
    }

    fn public(self) -> Option<E> {
        Some(self)
    }
}

impl Value for Sym {
    fn square(self) -> Self {
        self * self
    }

    fn require_eq(left: Self, right: Self, error: VerifierError) -> Result<(), VerifierError> {
        crate::zk::record::require_eq(left, right, error)
    }

    fn require_nonzero(self, error: VerifierError) -> Result<(), VerifierError> {
        crate::zk::record::require_nonzero(self, error)
    }

    fn read(sent: E, key: Option<usize>) -> Self {
        match key {
            Some(key) => crate::zk::record::hidden(sent, key),
            None => Sym::Const(sent),
        }
    }

    fn constraints(table: &Table, columns: &[Self]) -> Vec<Self> {
        (table.recorded_constraints)(columns)
    }

    fn public(self) -> Option<E> {
        match self {
            Sym::Const(value) => Some(value),
            Sym::Node(_) => None,
        }
    }
}

impl Value for GuestValue {
    fn square(self) -> Self {
        self * self
    }

    fn require_eq(left: Self, right: Self, error: VerifierError) -> Result<(), VerifierError> {
        crate::zk::guest::require_eq(left, right, error)
    }

    fn require_nonzero(self, error: VerifierError) -> Result<(), VerifierError> {
        crate::zk::guest::require_nonzero(self, error)
    }

    fn read(sent: E, key: Option<usize>) -> Self {
        match key {
            Some(key) => crate::zk::guest::read_hidden(sent, key),
            None => GuestValue::Const(sent),
        }
    }

    fn constraints(table: &Table, columns: &[Self]) -> Vec<Self> {
        (table.guest_constraints)(columns)
    }

    fn public(self) -> Option<E> {
        match self {
            GuestValue::Const(value) => Some(value),
            GuestValue::Lin { .. } => None,
        }
    }
}
