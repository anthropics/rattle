// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a file declares and names, from antt's parser alone.

use std::collections::BTreeSet;

use antt_elab::cst::Cst;
use antt_elab::cst::Decl;
use antt_elab::cst::DeclId;
use antt_elab::cst::Expr;
use antt_elab::cst::ExprId;
use antt_elab::cst::Item;
use antt_elab::cst::Mark;
use antt_elab::cst::RecField;
use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::ESCAPE_CLOSE;
use antt_elab::token::ESCAPE_OPEN;
use antt_elab::token::TokIx;
use antt_elab::token::TokKind;
use antt_elab::token::Tokens;
use antt_elab::token::lex;

pub struct Names(pub(crate) Vec<String>);

impl Names {
    pub fn count(&self) -> usize {
        self.0.len()
    }

    pub fn get(&self, index: usize) -> &str {
        &self.0[index]
    }
}

/// The functions that a file declares `pub`, including those in `mod _` and `mutual` blocks. A file
/// that doesn't parse has none, and checking it says why.
pub fn public_functions(text: &str) -> Names {
    read(text, |text, tokens, file| {
        let name = |(id, is_public)| match file.decl(id) {
            Decl::Sig { name, .. } if is_public => Some(tokens.text(text, *name).to_string()),
            _ => None,
        };
        outermost_in(file).into_iter().filter_map(name).collect()
    })
}

/// The children that a file declares by `pub mod`.
pub fn public_modules(text: &str) -> Names {
    read(text, |text, tokens, file| {
        let public = file.mods().into_iter().filter(|(_, is_public)| *is_public);
        Vec::from_iter(public.map(|(name, _)| tokens.text(text, name).to_string()))
    })
}

/// Each field of each function whose result is written as a record, as `function.field`.
pub fn given_fields(text: &str) -> Names {
    read(text, |text, tokens, file| {
        let mut found = Vec::new();
        for (id, _) in outermost_in(file) {
            let Decl::Def { body, .. } = file.decl(id) else {
                continue;
            };

            let function = tokens.text(text, file.first_of_a_decl(id));
            for field in fields_of(file, *body) {
                found.push(format!("{function}.{}", tokens.text(text, field.name)));
            }
        }
        found
    })
}
