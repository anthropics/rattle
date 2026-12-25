/* Fills the "most active Rattle fork" numbers from stats.json and says how old
   they are. The committed values stay on screen until this runs, and stay there
   if the file cannot be read: a number that cannot be read must not become a
   blank. stats.json is refreshed by .github/scripts/site_stats.py after a
   deploy, so the age line is the honest part. */
(function () {
  "use strict";

  var box = document.getElementById("stats");
  if (!box) return;
  var stamp = document.getElementById("stats-stamp");
  var zh = document.documentElement.getAttribute("lang") === "zh-CN";

  /* The age reads as a phrase on its own: "5 minutes ago", "5 分钟前". */
  function age(when) {
    var hours = Math.max(0, (Date.now() - when.getTime()) / 36e5);
    var value, unit;
    if (hours < 1) {
      value = Math.max(1, Math.round(hours * 60));
      unit = value === 1 ? "minute" : "minutes";
    } else if (hours < 48) {
      value = Math.round(hours);
      unit = value === 1 ? "hour" : "hours";
    } else {
      value = Math.round(hours / 24);
      unit = value === 1 ? "day" : "days";
    }
    return zh ? value + " " + {minute: "分钟", hour: "小时", day: "天"}[unit.replace(/s$/, "")] + "前"
              : value + " " + unit + " ago";
  }

  function fill(stats) {
    var nodes = box.querySelectorAll("[data-stat]");
    for (var i = 0; i < nodes.length; i++) {
      var key = nodes[i].getAttribute("data-stat");
      if (typeof stats[key] === "number") {
        nodes[i].textContent = stats[key].toLocaleString(zh ? "zh-CN" : "en-US");
      }
    }
    if (!stamp || !stats.updated) return;
    var when = new Date(stats.updated);
    if (isNaN(when.getTime())) return;
    var template = stamp.getAttribute("data-template") || "";
    stamp.innerHTML = template.replace("{age}", '<span class="ago">' + age(when) + "</span>");
  }

  fetch("stats.json", { cache: "no-cache" })
    .then(function (response) { return response.ok ? response.json() : null; })
    .then(function (stats) { if (stats) fill(stats); })
    .catch(function () { /* the committed numbers stay on screen */ });
})();
