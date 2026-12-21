/* Language switcher for the bilingual GitHub Pages site.
   No redirect: the reader picks, we remember. Links are plain relative
   hrefs, so the site works under any project path (…/rattle_for_deepseek_harness/). */
(function () {
  "use strict";

  var KEY = "rattle-pages-lang";

  function store(lang) {
    try { localStorage.setItem(KEY, lang); } catch (e) { /* private mode: fine */ }
  }

  function read() {
    try { return localStorage.getItem(KEY); } catch (e) { return null; }
  }

  /* "en" or "zh-CN", from <html lang> */
  function current() {
    return document.documentElement.getAttribute("lang") === "zh-CN" ? "zh-CN" : "en";
  }

  /* The other language's URL, relative to this page. */
  function alternate() {
    return current() === "zh-CN" ? "../" : "zh/";
  }

  function mark() {
    var here = current();
    var links = document.querySelectorAll("[data-lang]");
    for (var i = 0; i < links.length; i++) {
      var a = links[i];
      if (a.getAttribute("data-lang") === here) {
        a.setAttribute("aria-current", "true");
      } else {
        a.removeAttribute("aria-current");
      }
    }
  }

  function remember() {
    var links = document.querySelectorAll("[data-lang]");
    for (var i = 0; i < links.length; i++) {
      links[i].addEventListener("click", function () {
        store(this.getAttribute("data-lang"));
      });
    }
  }

  /* A reader who has said, on this site before, that they read the other
     language gets a one-line hint. Never a redirect. */
  function hint() {
    var saved = read();
    var here = current();
    if (!saved || saved === here) return;
    var wanted = here === "en" ? "zh-CN" : "en";
    if (saved !== wanted) return;
    var box = document.createElement("p");
    box.className = "note";
    var label = saved === "zh-CN" ? "简体中文版" : "English version";
    box.innerHTML = '<a href="' + alternate() + '">' + label + "</a>";
    var hero = document.querySelector(".hero");
    if (hero) hero.appendChild(box);
  }

  function ready(fn) {
    if (document.readyState === "loading") {
      document.addEventListener("DOMContentLoaded", fn);
    } else {
      fn();
    }
  }

  ready(function () { mark(); remember(); hint(); });
})();
