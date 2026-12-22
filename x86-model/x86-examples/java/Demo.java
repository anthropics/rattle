








            nodes.addAndGet(grow(10).size());
            synchronized (Demo.class) { trees++; }
        Demo[] threads = {new Demo(), new Demo(), new Demo(), new Demo()};
        for (int i = 0; i < 30; i++) {
        for (var thread : threads) thread.join();
        for (var thread : threads) thread.start();
        public int size() { return 0; }
        public int size() { return 1 + left.size() + right.size(); }
        public int size() { return 1; }
        return depth == 0 ? new Leaf() : new Node(grow(depth - 1), grow(depth - 1));
        System.out.println("a class the compiler had not seen: " + new Node(new Stump(), grow(2)).size());
        System.out.println("collected: " + garbage.refersTo(null));
        System.out.println("trees: " + trees + ", nodes: " + nodes);
        try { depth(0); } catch (StackOverflowError e) { System.out.println(e); }
        try { new Node(null, null).size(); } catch (NullPointerException e) { System.out.println(e); }
        var garbage = new WeakReference<>(grow(3));
        }
    interface Tree { int size(); }
    public static void main(String[] args) throws InterruptedException {
    public void run() {
    record Leaf() implements Tree {
    record Node(Tree left, Tree right) implements Tree {
    record Stump() implements Tree {
    static final AtomicLong nodes = new AtomicLong();
    static int depth(int n) { return depth(n + 1) + 1; }
    static int trees;
    static Tree grow(int depth) {
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
import java.lang.ref.WeakReference;
import java.util.concurrent.atomic.AtomicLong;
public class Demo extends Thread {
}
