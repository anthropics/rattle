






            order.push(node);
            pending.extend(edges[node].iter().map(|&next| (next, false)));
            pending.push((node, true));
        .iter()
        .map(|&node| postorder(&reversed, node, &mut seen));
        .rev()
        if is_finished {
        successors.iter().for_each(|&to| reversed[to].push(from));
        Vec::from_iter((0..edges.len()).flat_map(|node| postorder(edges, node, &mut seen)));
        }
        } else if !std::mem::replace(&mut seen[node], true) {
    components
    components.iter_mut().for_each(|component| component.sort());
    components.reverse();
    for (from, successors) in edges.iter().enumerate() {
    let components = finished
    let finished =
    let mut components = Vec::from_iter(components.filter(|component| !component.is_empty()));
    let mut order = Vec::new();
    let mut pending = vec![(start, false)];
    let mut reversed = vec![Vec::new(); edges.len()];
    let mut seen = vec![false; edges.len()];
    order
    seen.fill(false);
    while let Some((node, is_finished)) = pending.pop() {
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The strongly connected components of a graph, by Kosaraju's algorithm.
/// Each component comes after those that it has an edge to. `edges[node]` are a node's successors.
/// Visits the nodes that `start` reaches and that weren't seen before.
pub(crate) fn cycles_in_order(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
pub(crate) fn postorder(edges: &[Vec<usize>], start: usize, seen: &mut [bool]) -> Vec<usize> {
}
}
