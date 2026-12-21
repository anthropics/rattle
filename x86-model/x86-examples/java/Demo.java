// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
import java.lang.ref.WeakReference;
import java.util.concurrent.atomic.AtomicLong;

public class Demo extends Thread {
    interface Tree { int size(); }

    record Leaf() implements Tree {
        public int size() { return 1; }
    }

    record Node(Tree left, Tree right) implements Tree {
        public int size() { return 1 + left.size() + right.size(); }
    }

    record Stump() implements Tree {
        public int size() { return 0; }
    }

    static Tree grow(int depth) {
        return depth == 0 ? new Leaf() : new Node(grow(depth - 1), grow(depth - 1));
    }

