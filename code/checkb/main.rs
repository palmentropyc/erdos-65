// Second checker for the certificates of Erdos problem 65(ii), k = 3. Written separately from leafa.h.
// All real numbers are upper bounds (Hi) or lower bounds (Lo); each operation is rounded to the next double outward.
use std::collections::{BTreeMap, HashMap};
use std::env;
use std::fs;
use std::process::exit;

#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
struct Hi(f64); // an upper bound of a nonnegative real
#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
struct Lo(f64); // a lower bound of a nonnegative real, >= 0

#[inline(always)]
fn nu(x: f64) -> f64 { x.next_up() }
#[inline(always)]
fn nd(x: f64) -> f64 { let y = x.next_down(); if y < 0.0 { 0.0 } else { y } }

impl Hi {
    #[inline(always)] fn add(self, o: Hi) -> Hi { Hi(nu(self.0 + o.0)) }
    #[inline(always)] fn mul(self, o: Hi) -> Hi { if self.0 == 0.0 || o.0 == 0.0 { Hi(0.0) } else { Hi(nu(self.0 * o.0)) } }
    #[inline(always)] fn div(self, o: Lo) -> Hi { if o.0 <= 0.0 { Hi(f64::INFINITY) } else { Hi(nu(self.0 / o.0)) } }
    #[inline(always)] fn sub(self, o: Lo) -> Hi { let d = self.0 - o.0; if d <= 0.0 { Hi(if d == 0.0 { 0.0 } else { nu(d).max(0.0) }) } else { Hi(nu(d)) } }
    #[inline(always)] fn min(self, o: Hi) -> Hi { if self.0 < o.0 { self } else { o } }
    #[inline(always)] fn max(self, o: Hi) -> Hi { if self.0 > o.0 { self } else { o } }
    fn sqrt(self) -> Hi { Hi(nu(self.0.sqrt())) }
}
impl Lo {
    #[inline(always)] fn add(self, o: Lo) -> Lo { Lo(nd(self.0 + o.0)) }
    #[inline(always)] fn mul(self, o: Lo) -> Lo { Lo(nd(self.0 * o.0)) }
    #[inline(always)] fn div(self, o: Hi) -> Lo { if o.0 == 0.0 { Lo(f64::MAX) } else { Lo(nd(self.0 / o.0)) } }
    #[inline(always)] fn sub(self, o: Hi) -> Lo { let d = self.0 - o.0; if d <= 0.0 { Lo(0.0) } else { Lo(nd(d)) } }
    #[inline(always)] fn min(self, o: Lo) -> Lo { if self.0 < o.0 { self } else { o } }
    fn sqrt(self) -> Lo { Lo(nd(self.0.sqrt())) }
}
fn hq(a: i64, b: i64) -> Hi { Hi(nu(a as f64 / b as f64)) }
fn lq(a: i64, b: i64) -> Lo { Lo(nd(a as f64 / b as f64)) }
fn hpow(x: Hi, mut n: u64) -> Hi { let mut r = Hi(1.0); let mut b = x; while n > 0 { if n & 1 == 1 { r = r.mul(b); } n >>= 1; if n > 0 { b = b.mul(b); } } r }
fn lpow(x: Lo, mut n: u64) -> Lo { let mut r = Lo(1.0); let mut b = x; while n > 0 { if n & 1 == 1 { r = r.mul(b); } n >>= 1; if n > 0 { b = b.mul(b); } } r }
/// x^(k/2)
fn hhalf(x: Hi, k: u32) -> Hi { let r = hpow(x, (k / 2) as u64); if k % 2 == 1 { r.mul(x.sqrt()) } else { r } }
fn lhalf(x: Lo, k: u32) -> Lo { let r = lpow(x, (k / 2) as u64); if k % 2 == 1 { r.mul(x.sqrt()) } else { r } }
/// exp(t) from above: halve the argument until t <= 1/4, Taylor polynomial with geometric remainder, square back
fn hexp(t: Hi) -> Hi { let mut x = t; let mut k = 0; while x.0 > 0.25 { x = Hi(x.0 / 2.0); k += 1; } let mut s = Hi(1.0); let mut q = Hi(1.0); for i in 1..13 { q = q.mul(x).div(Lo(i as f64)); s = s.add(q); } s = s.add(q); for _ in 0..k { s = s.mul(s); } s }

/// A node of the certificate. block = Some((u, v)): at least one undecided length in u..=v is a cycle length.
#[derive(Clone)]
struct Node { st: Vec<u8>, block: Option<(usize, usize)> }
/// all0: upper bound of the reciprocal sum of the undecided cycle lengths; rho: the same after one length of the block has been set aside
struct Spec { g: usize, st: Vec<u8>, rho: Hi, all0: Hi, pres: Vec<usize>, block: Vec<usize>, neg: bool }
impl Spec {
    fn new(g: usize, nd_: &Node) -> Spec {
        let mut st = nd_.st.clone(); let dead = |st: Vec<u8>, pres: Vec<usize>| Spec { g, st, rho: Hi(0.0), all0: Hi(0.0), pres, block: vec![], neg: true };
        let fits = |c: usize, r: Hi| nu(c as f64 * r.0) >= 1.0;
        let budget_of = |pres: &Vec<usize>| -> Option<Hi> { let mut spent = Lo(0.0); for &c in pres { spent = spent.add(lq(1, c as i64)); } let d = hq(5, 12).0 - spent.0; if d < 0.0 { None } else { Some(Hi(nu(d))) } };
        let mut pres: Vec<usize> = (g..st.len()).filter(|&c| st[c] == 1).collect();
        let mut all0 = match budget_of(&pres) { None => return dead(st, pres), Some(r) => r }; let mut rho = all0; let mut block = vec![];
        if let Some((u, v)) = nd_.block {
            block = (u..=v).filter(|&c| st[c] == 2 && fits(c, all0)).collect(); for c in u..=v { if st[c] == 2 && !block.contains(&c) { st[c] = 0; } }
            if block.is_empty() { return dead(st, pres); } // no length of the block fits
            if block.len() == 1 { st[block[0]] = 1; pres.push(block[0]); pres.sort(); block.clear(); all0 = match budget_of(&pres) { None => return dead(st, pres), Some(r) => r }; rho = all0; }
            else { let d = all0.0 - lq(1, block[block.len() - 1] as i64).0; if d < 0.0 { return dead(st, pres); } rho = Hi(nu(d)); } }
        for c in g..st.len() { if st[c] == 2 && !block.contains(&c) && !fits(c, rho) { st[c] = 0; } } while st.len() < 6002 && !fits(st.len(), rho) { st.push(0); }
        Spec { g, st, rho, all0, pres, block, neg: false }
    }
    fn n(&self) -> usize { self.st.len() }
    /// 0 absent, 1 present, 2 undecided
    #[inline(always)] fn at(&self, c: usize) -> u8 { if c < self.g { 0 } else if c < self.st.len() { self.st[c] } else { 2 } }
    /// as above; an undecided length whose reciprocal exceeds the remaining budget is absent
    #[inline(always)] fn eff(&self, c: usize) -> u8 { let s = self.at(c); let r = if !self.block.is_empty() && c >= self.block[0] && c <= self.block[self.block.len() - 1] { self.all0 } else { self.rho }; if s == 2 && nu(c as f64 * r.0) < 1.0 { 0 } else { s } }
}

/// largest possible value of sum of values over a set of undecided lengths with sum of costs <= rho (fractional relaxation)
fn budget(items: &mut Vec<(f64, f64)>, rho: Hi) -> Hi { // (value upper bound, cost lower bound)
    let mut mass = 0.0; for x in items.iter() { mass += x.1; }
    if mass > rho.0 { items.sort_unstable_by(|a, b| (b.0 * a.1).partial_cmp(&(a.0 * b.1)).unwrap()); }
    // price: ratio of the item at which the budget is used up
    let mut left = rho.0; let mut price = 0.0; if mass > rho.0 { for x in items.iter() { left -= x.1; if left <= 0.0 { price = x.0 / x.1; break; } } }
    let mut t = rho.mul(Hi(price)); let pl = Lo(price);
    for x in items.iter() { let e = Hi(x.0).sub(pl.mul(Lo(x.1))); if x.0 > pl.mul(Lo(x.1)).0 { t = t.add(e); } }
    t
}
fn dist_ok(len: usize, d: usize, g: usize) -> bool { // can two vertices at distance d (d = g/2+1 stands for all larger ones) be joined by a path of length len < g
    let top = g / 2 + 1; if d == top { len >= top } else if 2 * d < g { len == d || len + d >= g } else { len >= d } }

fn both_ends_lo(r: Hi) -> Lo { if r.0 > 0.5 { return Lo(0.0); } let e = Hi(3.0).mul(r).sub(Lo(1.0)); lq(4, 9).mul(Lo(1.0).sub(Hi(2.5).mul(e).mul(e))) }
fn one_end_lo(r: Hi) -> Lo { if r.0 >= 1.0 { return Lo(0.0); } if r.0 <= 0.5 { let e = Hi(3.0).mul(r).sub(Lo(1.0)); lq(2, 3).mul(Lo(1.0).sub(e.mul(e))) } else { let l = Lo(1.0).sub(r); Lo(2.0).mul(Lo(nd(r.0))).mul(l) } }

struct Walk { m: Vec<Hi>, f: Vec<Hi> }
fn step_ok(s: &Spec, wk: &Walk, h: usize, th: f64) -> bool {
    let g = s.g; let top = g / 2 + 1; let p = wk.m[h - 1]; let w = Lo(p.0).mul(Lo(th)); let r = Hi(1.0).div(Lo(3.0).mul(Lo(th)));
    let q: Vec<Hi> = (0..h).map(|k| wk.m[k].div(w)).collect(); let fq: Vec<Hi> = (0..h).map(|k| wk.f[k].div(w)).collect();
    let prod = |l: usize, a: usize, b: usize| -> Hi { wk.m[l].mul(q[a]).mul(fq[b]) }; // simple path of length l, free pieces a and b, b starting at x with an excluded first edge
    let db = both_ends_lo(r);
    if db.0 > 0.0 {
        let mut ch: Vec<Vec<Hi>> = vec![vec![Hi(0.0); top + 1]; h + 1];
        for m in 1..=h / 2 { for t in 1..=m {
            let mult = Hi(if t == m { 1.0 } else { 2.0 }); let near = wk.f[m].mul(q[h - m]); let farr = wk.f[h - m].mul(q[m]); let c1 = t + m;
            if s.at(c1) != 0 { let v = if 2 * m == h && t == m { near.min(farr) } else { mult.mul(near.add(farr)) }; for d in 1..=top { ch[c1][d] = ch[c1][d].add(v); } }
            if 2 * m == h { continue; }
            let c2 = h - m + t; if s.at(c2) != 0 { let v = mult.mul(near.min(prod(c1, h - m, h - t)).add(farr.min(prod(c1, h - t, h - m)))); for d in 1..=top { if c1 >= g || dist_ok(c1, d, g) { ch[c2][d] = ch[c2][d].add(v); } } }
        } }
        if (1..=top).all(|d| total(s, &ch, d).0 < db.0) { return true; }
    }
    let da = one_end_lo(r);
    if da.0 > 0.0 {
        let mut ch: Vec<Vec<Hi>> = vec![vec![Hi(0.0); top + 1]; 2 * h];
        for t in 1..h { let v = wk.f[t].mul(q[h - t]); if s.at(2 * t) != 0 { for d in 1..=top { ch[2 * t][d] = ch[2 * t][d].add(v); } }
            for j in t + 1..h { let c = t + j; if s.at(c) == 0 || (h - t) + (h - j) < g { continue; } let l = t + h - j; let v = Hi(2.0 * wk.f[j].mul(q[h - j]).min(wk.f[t].mul(q[h - t])).min(prod(l, h - t, j)).0);
                for d in 1..=top { if l >= g || dist_ok(l, d, g) { ch[c][d] = ch[c][d].add(v); } } } }
        if (1..=top).all(|d| total(s, &ch, d).0 < da.0) { return true; }
    }
    false
}
fn total(s: &Spec, ch: &Vec<Vec<Hi>>, d: usize) -> Hi { let mut t = Hi(0.0); let mut it = vec![]; for c in s.g..ch.len() { let v = ch[c][d]; if v.0 > 0.0 { if s.at(c) == 1 { t = t.add(v); } else { it.push((v.0, lq(1, c as i64).0)); } } } if it.is_empty() { t } else { t.add(budget(&mut it, s.rho)) } }
fn walk_prefix(s: &Spec, h0: usize) -> Walk {
    let mut wk = Walk { m: vec![Hi(1.0)], f: vec![Hi(1.0)] };
    for h in 1..h0 { let p = wk.m[h - 1];
        let m = if s.at(2 * h) != 0 { p } else if h < s.g { p.div(Lo(3.0)) } else {
            // smallest multiple of 2^-16 that can be certified
            let (mut a, mut b) = (21845i64, 65536i64); if !step_ok(s, &wk, h, 65535.0 / 65536.0) { a = 65535; } else { b = 65535; }
            while b - a > 1 { let c = (a + b) / 2; if step_ok(s, &wk, h, c as f64 / 65536.0) { b = c; } else { a = c; } }
            p.mul(hq(b, 65536)) };
        wk.m.push(m); wk.f.push(m.min(p.mul(hq(2, 3)))); }
    wk
}
#[derive(Clone, Copy, Debug)]
struct WP { h0: usize, t4: usize, a1: u32, a2: u32, b4: usize, e1: u32, mm: usize, e2: u32, e3: u32 }
struct Pow { up: Vec<Hi>, inv: Vec<Hi> } // w^i, w^-i with z = w^16
fn walk_leaf(s: &Spec, q: WP, slack: &mut f64) -> bool {
    let (g, n, h0) = (s.g, s.n(), q.h0); if q.mm < 40 || q.mm < h0 || q.mm > 400 || 2 * h0 > n + 1 || h0 < 4 || q.a1 < 4 || q.a2 <= 4 || q.a2 < q.a1 || q.b4 < 5 || q.t4 < 4 * h0 || q.e1 >= 1 << 30 || q.e2 >= 1 << 30 || q.e3 >= 1 << 30 || q.e2 & 1 == 1 || q.e3 & 1 == 1 || (q.e3 != 0 && n < 62) { return false; }
    let wk = walk_prefix(s, h0); let mu = wk.m[h0 - 1]; let top = g / 2 + 1; let t = q.t4 as f64 / 4.0; let bb = t * q.b4 as f64 / 4.0; // exact doubles
    let rho = s.rho;
    // p: lower bound of U_h / h
    let mut wt = Hi((2 + 2 * q.e2.count_ones() + q.e1.count_ones()) as f64); for e in 1..30 { if q.e3 >> e & 1 == 1 { wt = wt.add(hq(n as i64, (n - e) as i64)); } }
    let tau = wt.mul(rho).mul(hq(h0 as i64, h0 as i64 - 1)); if !(tau.0 < 20.0) { return false; }
    let mut p = Lo(1.0).div(hexp(tau)); for &c in &s.pres { if c % 2 == 0 && c >= 2 * h0 { p = p.mul(Lo(1.0).sub(hq(2, c as i64))); } }
    if p.0 <= 0.0 { return false; }
    let tp = Hi(t).div(p); let ntp = tp.0.ceil() as u64 + 1;
    // eps from a list of multiples of 2^-34
    let mut eps = 0.0; let mut k = 16.0f64; while k < 3.0e9 { let e = k.floor() / 17179869184.0; let iv = Hi(1.0).div(Lo(1.0).sub(Hi(e))); let mut sum = Hi(0.0); let mut opt = Hi(0.0); let mut pw = hpow(iv, g as u64 - 1);
        for a in g..n { let st = s.at(a); if st != 0 { let v = (if a - 1 < h0 { wk.m[a - 1] } else { mu }).mul(pw); if st == 1 { sum = sum.add(v); } else { opt = opt.max(Hi(a as f64).mul(v)); } } pw = pw.mul(iv); }
        opt = opt.max(Hi((ntp + 1) as f64).mul(mu).mul(hpow(iv, ntp))); if sum.add(rho.mul(opt)).0 < e { eps = e; break; } k *= 1.25; }
    if eps == 0.0 { return false; }
    // z = w^16 with z^(j/4096) (1-eps) >= 1 for j = floor(4096 p)
    let j = (4096.0 * p.0).floor() as u64; if j == 0 { return false; } let om = lpow(Lo(1.0).sub(Hi(eps)), 256); // w^(16 j) (1-eps)^4096 >= 1  <=  w^j (1-eps)^256 >= 1
    let mut w = 1.0 + eps * 256.0 / j as f64; let mut ok = false; for _ in 0..60 { if lpow(Lo(w), j).mul(om).0 >= 1.0 { ok = true; break; } w = 1.0 + (w - 1.0) * 1.004; } if !ok { return false; }
    let len = 16 * (q.mm + 1 + t.ceil() as usize) + 32; let mut pw = Pow { up: vec![Hi(1.0)], inv: vec![Hi(1.0)] }; let iw = Hi(1.0).div(Lo(w)); for i in 1..=len { let a = pw.up[i - 1].mul(Hi(w)); let b = pw.inv[i - 1].mul(iw); pw.up.push(a); pw.inv.push(b); }
    let zup = |x: Hi| -> Hi { let i = (x.0 * 16.0).ceil() as usize; if i <= len { pw.up[i] } else { Hi(f64::INFINITY) } };
    let zin = |x: Lo| -> Hi { let i = ((x.0 * 16.0).floor() as usize).min(len); pw.inv[i] };
    let tb = Hi(t / bb).max(hq(4, q.b4 as i64)); let phi_b = hhalf(tb, q.a1);
    let phi = |u: Lo| -> Hi { if u.0 <= t { Hi(1.0) } else if u.0 <= bb { hhalf(Hi(t).div(u), q.a1) } else { phi_b.mul(hhalf(Hi(bb).div(u), q.a2)) } };
    let phi_inv = |u: Hi| -> Hi { if u.0 <= t { Hi(1.0) } else if u.0 <= bb { hhalf(u.div(Lo(t)), q.a1) } else { hhalf(hq(q.b4 as i64, 4), q.a1).mul(hhalf(u.div(Lo(bb)), q.a2)) } };
    let red = hq(2, 3).mul(zup(Hi(1.0))).mul(hhalf(Hi(1.0).add(Hi(1.0).div(Lo(t))), q.a1).max(hhalf(Hi(1.0).add(Hi(1.0).div(Lo(bb).sub(Hi(1.0)))), q.a2))).min(Hi(1.0));
    let bit = |m: u32, e: usize| -> bool { e < 30 && (m >> e) & 1 == 1 };
    let t0 = t.floor() as usize + 1; let single = if n <= 150 { (2 * n + 10).max((1.5 * t) as usize) } else { (2 * h0).max(t as usize + 30) }; let last = (8 * n).max((4.0 * bb).ceil() as usize).max(2 * q.mm).max(n + 400);
    *slack = 9.0;
    let mut h1 = t0;
    loop {
        let mut unb = h1 >= last; let h2 = if h1 < single { h1 } else { (h1 as f64 * 1.05) as usize };
        loop {
            let r = block(s, q, &wk, h1, h2, unb, t, bb, p, rho, mu, red, phi_b, top, &phi, &phi_inv, &zup, &zin, &bit);
            if r > 0.0 { if r < *slack { *slack = r; } break; }
            if unb && h1 < 120 * n { unb = false; continue; }
            return false;
        }
        if unb { return true; } if h1 >= 120 * n { return false; } h1 = h2 + 1;
    }
}
#[allow(clippy::too_many_arguments)]
fn block(s: &Spec, q: WP, wk: &Walk, h1: usize, h2: usize, unb: bool, t: f64, bb: f64, p: Lo, rho: Hi, mu: Hi, red: Hi, phi_b: Hi, top: usize,
    phi: &dyn Fn(Lo) -> Hi, phi_inv: &dyn Fn(Hi) -> Hi, zup: &dyn Fn(Hi) -> Hi, zin: &dyn Fn(Lo) -> Hi, bit: &dyn Fn(u32, usize) -> bool) -> f64 {
    let (g, n, h0) = (s.g, s.n(), q.h0); let mm = if unb { q.mm } else { q.mm.min(h2 / 2) }; let one = h1 == h2; let mut worst = 9.0f64; let mi = mm as i64; let (h1i, h2i) = (h1 as i64, h2 as i64);
    let y0 = if unb { p.0 } else { Lo(t).div(Hi(h2 as f64)).0.max(p.0) }.min(1.0); let parts = if h1 as f64 <= t * 1.05 { 1 } else { ((1.0 / y0).ln() / 0.15).ceil().max(1.0) as usize };
    let mut cuts = vec![y0]; for i in 1..parts { let c = y0 * (1.0 / y0).powf(i as f64 / parts as f64); let l = *cuts.last().unwrap(); cuts.push(c.max(l).min(1.0)); } cuts.push(1.0);
    // which lengths in a window can occur: 0 none, 1 certain to be charged, 2 undecided and chargeable, 3 undecided but excluded for unknown lengths
    let look = |a: i64, b: i64, ex: bool| -> u8 { if unb { return if ex { 0 } else { 1 }; } let mut r = 0u8; let mut c = a.max(g as i64); while c <= b { match s.at(c as usize) { 1 => return 1, 2 => { if (c as usize) < n || !ex { r = 2; } else if r == 0 { r = 3; } } _ => {} } if c as usize >= n { break; } c += 1; } r };
    let mid_state: Vec<u8> = (-mi + 1..mi).map(|e| look(h1i - e, h2i - e, if e >= 0 { bit(q.e1, e as usize) } else { bit(q.e3, (-e) as usize) })).collect();
    let high_state: Vec<u8> = (0..=2 * mi).map(|u| look(2 * h1i - u, 2 * h2i - u, u % 2 == 0 && bit(q.e2, (u / 2) as usize))).collect();
    for v in cuts.windows(2) { let (ya, yb) = (Lo(v[0]), Hi(v[1]));
        let ulo = Lo(ya.mul(Lo(h1 as f64)).0.max(t)); let uhi = if unb { Hi(f64::INFINITY) } else { Hi(yb.mul(Hi(h2 as f64)).0.max(t)) };
        let bm: Vec<Hi> = (0..=2 * mm).map(|m| if m < h0 { wk.m[m] } else { let u = ya.mul(Lo(m as f64)); mu.mul(phi(u)).mul(zin(u.sub(Hi(t)))) }).collect();
        let ratio = |x: f64, m: usize| -> Hi { let mut r = Hi(nu((x + m as f64) / x)); r = Hi(nu(r.0)); let half = if 2 * m <= h1 { hq(h1 as i64, (h1 - m) as i64) } else { Hi(2.0) }; r = r.min(half).min(Hi(2.0)); if !unb { r = r.min(uhi.div(Lo(x))); } if ulo.0 > m as f64 { r = r.min(Hi(1.0).div(Lo(1.0).sub(Hi(m as f64).div(ulo)))); } r.max(Hi(1.0)) };
        // rest[m] >= M_{h-m}/M_h, rest_f[m] >= f(h-m)/M_h
        let mut rest = vec![Hi(0.0); mm + 1]; let mut rest_f = vec![Hi(0.0); mm + 1]; let mut near = vec![Hi(0.0); mm + 1]; let mut farr = vec![Hi(0.0); mm + 1];
        for m in 1..=mm {
            let exact = !unb && one && h1 < 2 * h0 && h1 - m < h0; if !unb && !one && h1 < 2 * h0 { return -1.0; }
            if exact { let c = phi_inv(uhi).mul(zup(uhi.sub(Lo(t)))).div(Lo(mu.0)); rest[m] = wk.m[h1 - m].mul(c); rest_f[m] = wk.f[h1 - m].mul(c); }
            else { let over = if unb { Hi(m as f64) } else { Hi(m as f64).min(uhi.sub(Lo(t))) }; rest[m] = hhalf(ratio(t, m), q.a1).mul(hhalf(ratio(bb, m), q.a2 - q.a1)).mul(zup(over)); rest_f[m] = rest[m].mul(red); }
            near[m] = (if m < h0 { wk.f[m] } else { bm[m].mul(red) }).mul(rest[m]); farr[m] = bm[m].mul(rest_f[m]);
        }
        let r = rest[1].div(Lo(3.0));
        let mut beyond = Hi(0.0); // positions m > mm
        if unb || h2 / 2 > mm { let x = (Hi(bb).div(ya).0.ceil() as usize).max(mm); let c0 = Hi(8.0).mul(red).mul(mu).mul(hhalf(Hi(2.0), q.a2)).mul(zup(Hi(t)));
            let flat = if x > mm { Hi((x as f64) * (x as f64 + 1.0) / 2.0 * (1.0 + 1e-15)) } else { Hi(0.0) };
            beyond = c0.mul(flat.add(phi_b.mul(hhalf(Hi(bb).div(ya), q.a2)).div(lhalf(Lo(x as f64), q.a2 - 4).mul(Lo((q.a2 - 4) as f64 / 2.0))))); }
        let mut part = -1.0f64;
        for mode in 0..2 { let d0 = if mode == 0 { both_ends_lo(r) } else { one_end_lo(r) }; if d0.0 <= 0.0 { continue; }
            // low[c]: c = t+j;  mid[e]: c = h-e;  high[u]: c = 2h-u
            let mut low = vec![Hi(0.0); 2 * mm + 1]; let mut high = vec![Hi(0.0); 2 * mm + 1]; let mut mid = vec![[Hi(0.0); 24]; 2 * mm];
            let mut put = |e: i64, l: usize, v: Hi| { let a = &mut mid[(e + mi) as usize]; if l >= g { a[0] = a[0].add(v); } else { for d in 1..=top { if dist_ok(l, d, g) { a[d] = a[d].add(v); } } } };
            let on = |e: i64| -> bool { let x = mid_state[(e + mi - 1) as usize]; x == 1 || x == 2 };
            for m in 1..=mm { let centre = one && 2 * m == h1; for k in 1..=m { let l = k + m; let dbl = Hi(if k == m { 1.0 } else { 2.0 });
                let cap = |a: usize, b: usize| -> Hi { if l < h1 { bm[l].mul(rest[a]).mul(rest_f[b]) } else { Hi(f64::INFINITY) } }; // free pieces h-a (any) and h-b (first edge excluded)
                if mode == 0 { low[l] = low[l].add(if centre && k == m { near[m].min(farr[m]) } else { dbl.mul(near[m].add(farr[m])) });
                    if !centre && on((m - k) as i64) { put((m - k) as i64, l, dbl.mul(near[m].min(cap(m, k)).add(farr[m].min(cap(k, m))))); } }
                else { low[l] = low[l].add(dbl.mul(near[m]));
                    if !centre { if k == m || l >= g { high[l] = high[l].add(dbl.mul(farr[m])); }
                        // near end x at t, end piece k': (t, k') = (k, m) and (m, k)
                        if on((m - k) as i64) { put((m - k) as i64, l, Hi(2.0).mul(near[k].min(farr[m]).min(cap(k, m)))); } }
                    if k < m && !(one && 2 * k == h1) && on(k as i64 - m as i64) { put(k as i64 - m as i64, l, Hi(2.0).mul(near[m].min(farr[k]).min(cap(m, k)))); } } } }
            let mut sure = beyond; for c in g..=(2 * mm).min(n.max(1) - 1) { if s.at(c) == 1 { sure = sure.add(low[c]); } }
            let mut fixed: Vec<(f64, f64)> = vec![];
            for u in 2..=2 * mm { if high[u].0 == 0.0 { continue; } match high_state[u] { 1 => sure = sure.add(high[u]), 2 => { if 2 * h1 - u <= (2 * mm).max(h2 + mm) { sure = sure.add(high[u]); } else { fixed.push((high[u].0, lq(1, (2 * h2 - u) as i64).0)); } } _ => {} } }
            let room = d0.sub(sure); if room.0 <= 0.0 { continue; }
            let lim = if unb { 2 * mm } else { (h2 - mm).min(2 * mm) }; for c in g..=lim { if s.at(c) == 2 && low[c].0 > 0.0 { fixed.push((low[c].0, lq(1, c as i64).0)); } }
            let best_low: Vec<Hi> = (-mi + 1..mi).map(|e| { let mut v = Hi(0.0); if !unb { let mut c = (h1i - e).max(g as i64); while c <= (h2i - e).min(2 * mi) { if s.at(c as usize) == 2 { v = v.max(low[c as usize]); } c += 1; } } v }).collect();
            let mut gap = 9.0f64; for d in 1..=top { let mut cert = Hi(0.0); let mut it = fixed.clone();
                for e in -mi + 1..mi { let x = mid[(e + mi) as usize]; let x = x[0].add(x[d]); let i = (e + mi - 1) as usize; let mut v = best_low[i]; match mid_state[i] { 1 => cert = cert.add(x), 2 => v = v.add(x), _ => {} } if v.0 > 0.0 { it.push((v.0, lq(1, h2i - e).0)); } }
                let tot = cert.add(budget(&mut it, rho)); gap = gap.min(if tot.0 < room.0 { room.0 - tot.0 } else { -1.0 }); if gap <= 0.0 { break; } }
            part = part.max(gap); if part > 0.0 { break; } }
        if part <= 0.0 { return -1.0; } worst = worst.min(part);
    }
    worst
}

// ---------------- tag leaf
fn rim_possible(a_list: &[usize], a: usize, h: usize) -> bool { // necessary conditions for a cycle of length h > last, minimal number of chords
    let m = *a_list.last().unwrap() as i64; let hh = h as i64; let a = a as i64; let has = |c: i64| c > 0 && a_list.binary_search(&(c as usize)).is_ok();
    for &x in a_list.iter().filter(|&&x| x as i64 <= a) { for &y in a_list { let d = x as i64 + y as i64 - hh; if d >= 2 && d % 2 == 0 { return true; } } }
    // two noncrossing jumps
    let jump = |x: i64, cap: i64| -> Option<i64> { (1..cap).find(|&s| has(hh + 2 * s - x)) };
    let mut two = false; 'o: for (i, &x) in a_list.iter().enumerate() { for &y in &a_list[i..] { let r = x as i64 + y as i64 - hh; if !has(r) { continue; } let cap = r.min(a); if let (Some(s), Some(t)) = (jump(x as i64, cap), jump(y as i64, cap)) { if s + t < cap { two = true; break 'o; } } } }
    if !two { return false; } if hh <= m + a - 2 { return true; }
    // attachments on the shortest arc cut off by a jump
    let mut jumps: Vec<(i64, i64)> = vec![]; for &x in a_list { for &y in a_list { let d = x as i64 + y as i64 - hh; if d >= 2 && d % 2 == 0 { let t = d / 2; let w = x as i64 - t; if w >= 1 && w < hh { jumps.push((w, t)); } } } }
    for &(d, s) in &jumps { if 2 * d > hh { continue; } if d <= a - 2 { return true; }
        let mut cand: Vec<(i64, i64, i64)> = vec![]; for l in 1..d { for &(w, t) in &jumps { if w >= d && w <= hh - d && l + w > d && l + w < hh && has(2 * l + w - d + s + t) && has(hh - 2 * l - w + d + s + t) { cand.push((l, w, t)); } } }
        let mut good = vec![false; cand.len()];
        for i in 0..cand.len() { let (l2, w2, t2) = cand[i]; good[i] = l2 <= a - 2 || (0..i).any(|k| { let (l1, w1, t1) = cand[k]; if !good[k] || l1 >= l2 || l2 - l1 > a - 2 { return false; } let (e1, e2) = (l1 + w1, l2 + w2); let y = l2 - l1 + (e2 - e1).abs() + t1 + t2; has(y) && (e1 >= e2 || has(hh + 2 * (t1 + t2) - y)) }); if good[i] && d - l2 <= a - 2 { return true; } } }
    false
}
/// every cycle length of a tree plus chords with fundamental cycles of length <= a (the j-th present length) lies in the returned list
fn closure(s: &Spec, j: usize) -> Option<Vec<usize>> { let a = s.pres[j - 1]; let mut m = a;
    loop { let list: Vec<usize> = (s.g..=m).filter(|&c| s.eff(c) != 0).collect(); if list.len() > 60 || m > 2000 { return None; }
        match (m + 1..=(m + a - 2).max(2 * m - s.g)).find(|&h| s.eff(h) != 0 && rim_possible(&list, a, h)) { None => return Some(list), Some(h) => m = h } } }
struct Tag<'a> { s: &'a Spec, z100: i64, zl: Vec<Lo> }
impl<'a> Tag<'a> {
    fn evens(&self, a: usize) -> usize { // number of possible even lengths below 2a; the length of the block that is set aside counts separately
        let mut b = if self.s.block.iter().any(|&c| c % 2 == 0 && c < 2 * a) { 1 } else { 0 }; let mut left = self.s.rho; let mut c = 2 * a - 2; let mut open = true; while c >= self.s.g { match self.s.eff(c) { 1 => b += 1, 2 => if open { let l = lq(1, c as i64); if l.0 > left.0 { open = false; } else { left = left.sub(l); b += 1; } }, _ => {} } c -= 2; } b }
    fn one(&self, a: usize, b: usize) -> Hi { let zl = self.zl[1]; let third = lq(1, 3); let mut sum = Lo(0.0); let mut term = Lo(1.0); // term = z^h 3^{-min(b,h+1)}
        for h in 0..=(a - 3) / 2 { if h > 0 { term = term.mul(zl); } if h + 1 <= b { term = term.mul(third); } sum = sum.add(term); if sum.0 > 1e250 { break; } } Hi(1.0).div(sum) }
    fn two(&self, a: usize, b: usize) -> Hi { let g = self.s.g; let (sg, a0) = (a / 2, (a - 1) / 2); let mut best = Hi(f64::INFINITY); if b > 200 || sg + 1 >= self.zl.len() { return best; } let zinv = lq(100, self.z100);
        let mut w = 1; while w < sg && 2 * w + 2 < g { let hsum = |r: usize| { let mut t = Lo(0.0); for h in sg - w..=sg { if h < r { t = t.add(self.zl[h]); } } t }; let sh = if a % 2 == 1 { Lo(1.0) } else { zinv }; let d = hsum(sg + 1).min(hsum(a0).add(sh.mul(hsum(a - 1 - a0)))); best = best.min(hpow(Hi(3.0), b as u64).div(d)); w += 1; } best }
}
fn tag_leaf(s: &Spec, z100: i64, j: usize, beta: i64) -> bool {
    if z100 <= 100 || z100 >= 300 || s.g < 5 || j > s.pres.len() { return false; } let z = lq(z100, 100); let mut zl = vec![Lo(1.0)]; for i in 0..400 { let x = zl[i].mul(z); zl.push(x); }
    if zl[s.g / 2].0 < 3.0 { return false; } let tg = Tag { s, z100, zl };
    let mut paid = Hi(0.0); if j > 0 { let be = hq(beta, 1000); let den = Lo(1.0).sub(be.mul(Hi(1.0).sub(lq(100, z100)))); if den.0 <= 0.0 { return false; } paid = be.div(den); }
    for &a in &s.pres[j..] { let b = tg.evens(a); paid = paid.add(tg.one(a, b).min(tg.two(a, b))); }
    let a_joint = if j > 0 { s.pres[j - 1] } else { 0 }; let mut w = Hi(0.0); for &a in &s.block { if a > a_joint { let b = tg.evens(a); w = w.max(tg.one(a, b).min(tg.two(a, b))); } } paid = paid.add(w);
    let room = lq(300 - z100, 100).sub(paid); if room.0 <= 0.0 { return false; } if s.rho.0 == 0.0 { return true; } let lim = room.div(s.rho);
    // undecided lengths; bound for large a: a z^2 3^(k + 2 a q) z^(-a/2), k = present even lengths, q = rho/(1+rho); quotient over a -> a+2 is (1+2/a) 3^(4q)/z
    let k = s.pres.iter().filter(|&&c| c % 2 == 0).count() + s.block.iter().any(|&c| c % 2 == 0) as usize; let q = s.rho.div(Lo(1.0).add(Lo(nd(s.rho.0)))); let ln3 = Hi(1.0986122886681099); // > log 3
    let step = hexp(Hi(4.0).mul(q).mul(ln3)).mul(hq(100, z100));
    let mut a = s.g; loop {
        if a % 32 == 0 && k as f64 + 2.0 * (a as f64) * q.0 + 1.0 <= (a as f64 - 4.0) / 2.0 && q.0 < 0.249 && Hi(1.0).add(hq(2, a as i64)).mul(step).0 < 1.0 {
            let val = |a: usize| -> Hi { // z^(2-a/2) = 1/z^(a/2-2), use z^((a-4)/2) >= z^floor
                let e = (a - 4) / 2; hexp(Hi(k as f64).add(Hi(2.0 * a as f64).mul(q)).mul(ln3)).mul(Hi(a as f64)).div(lpow(z, e as u64)) };
            if val(a).0 < lim.0 && val(a + 1).0 < lim.0 { return true; } }
        if a > 4000 { return false; }
        if a > a_joint && s.at(a) == 2 && nu(a as f64 * s.rho.0) >= 1.0 { let b = tg.evens(a); if !(Hi(a as f64).mul(tg.one(a, b)).0 < lim.0) { return false; } }
        a += 1; }
}

// ---------------- density of graphs with a prescribed set of cycle lengths
type Mark = (u32, u32); // (fundamental length l, height h of the lower end below the current vertex); upper end is l-1-h above it
type Pair = (Mark, Mark, u32); // two marks and the distance of their lower ends in the subtree
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Sub { marks: Vec<Mark>, pairs: Vec<Pair>, surplus: i64 }
fn above(m: &Mark) -> i64 { m.0 as i64 - 1 - m.1 as i64 }
struct Dens { ok: Vec<bool>, b: i64 }
impl Dens {
    fn has(&self, c: i64) -> bool { c >= 0 && (c as usize) < self.ok.len() && self.ok[c as usize] }
    // chords x, y with lower ends in different branches at the current vertex
    fn c2(&self, x: &Mark, y: &Mark) -> bool { self.has(2 + x.1 as i64 + y.1 as i64 + (above(x) - above(y)).abs()) }
    // p inside one branch, y in another: y up, across, one chord of p down, path, other chord up, back down to the vertex
    fn c3(&self, p: &Pair, y: &Mark) -> bool { for (lowc, hic) in [(&p.0, &p.1), (&p.1, &p.0)] { let (u, v, w) = (above(lowc), above(hic), above(y)); if u < v && u < w && !self.has(3 + y.1 as i64 + u + p.2 as i64 + (v - w).abs()) { return false; } } true }
    fn c4(&self, p: &Pair, q: &Pair) -> bool { for (r, s) in [(&q.0, &q.1), (&q.1, &q.0)] { let (a, b, c, d) = (above(&p.0), above(r), above(&p.1), above(s)); if (a.max(b) < c.min(d) || c.max(d) < a.min(b)) && !self.has(4 + p.2 as i64 + q.2 as i64 + (a - b).abs() + (c - d).abs()) { return false; } } true }
    fn meet(&self, x: &Comb, k: &Part) -> bool { x.marks.iter().all(|p| k.marks.iter().all(|q| self.c2(p, q))) && x.inn.iter().all(|p| k.marks.iter().all(|q| self.c3(p, q))) && k.pairs.iter().all(|p| x.marks.iter().all(|q| self.c3(p, q)))
        && k.pairs.iter().all(|p| x.inn.iter().chain(x.crs.iter()).all(|q| self.c4(p, q))) }
    /// all combinations that extend x by members of parts[cand[..]] (in this order, a subtree may be repeated); records what is left one step higher
    fn extend(&self, parts: &[&Part], x: &Comb, cand: &[usize], last: usize, rep: u32, only_first: usize, out: &mut BTreeMap<(Vec<Mark>, Vec<Pair>), i64>, left: &mut i64) -> bool {
        *left -= 1; if *left < 0 { return false; }
        let v = x.val - self.b; if v > 0 && only_first == usize::MAX { let mut km: Vec<Mark> = x.marks.iter().filter(|m| above(m) >= 2).cloned().collect(); km.sort(); km.dedup(); let mut kp: Vec<Pair> = x.inn.iter().chain(x.crs.iter()).filter(|p| above(&p.0) >= 2 && above(&p.1) >= 2).cloned().collect(); kp.sort(); kp.dedup(); if km.is_empty() { return false; } let e = out.entry((km, kp)).or_insert(v); if *e < v { *e = v; } }
        for (n, &i) in cand.iter().enumerate() { if only_first != usize::MAX && i != only_first { continue; } let k = parts[i]; let r = if i == last { rep + 1 } else { 1 }; if r > 8 { return false; }
            let mut y = x.clone(); for p in &x.marks { for q in &k.marks { y.crs.push(norm(*p, *q, p.1 + q.1)); } } y.marks.extend(k.marks.iter()); y.inn.extend(k.pairs.iter()); y.marks.sort(); y.marks.dedup(); for l in [&mut y.inn, &mut y.crs] { l.sort(); l.dedup(); } y.val += k.val;
            let from = if only_first != usize::MAX { 0 } else { n }; let c2: Vec<usize> = cand[from..].iter().cloned().filter(|&q| (q != i || !k.single) && self.meet(&y, parts[q])).collect();
            if !self.extend(parts, &y, &c2, i, r, usize::MAX, out, left) { return false; } }
        true }
    /// Table of representatives of subtrees with positive surplus. New entries are combined one after another with all entries treated before them;
    /// at the end every combination of the complete table is formed once more and must be implied by an entry of the table.
    fn prove(&self, lens: &[usize]) -> bool {
        let new_edges: Vec<Part> = lens.iter().map(|&l| Part { marks: vec![(l as u32, 0)], pairs: vec![], val: 1000, single: true }).collect(); let empty = Comb { marks: vec![], inn: vec![], crs: vec![], val: 0 };
        let mut table: Vec<Entry> = vec![]; let mut todo: Vec<usize> = vec![]; let mut round = 0;
        loop { round += 1; if round > 200000 { return false; } let mut out = BTreeMap::new(); let mut left = 3000000i64;
            // the newest entry of largest surplus first
            todo.retain(|&i| table[i].alive); let full = todo.is_empty() && round > 1;
            let first = if todo.is_empty() { usize::MAX } else { let p = (0..todo.len()).max_by_key(|&p| table[todo[p]].sub.surplus).unwrap(); todo.swap_remove(p) };
            if first != usize::MAX { table[first].done = true; }
            { let mut parts: Vec<&Part> = vec![]; let mut f = usize::MAX; for (i, e) in table.iter().enumerate() { if e.alive && e.done { if i == first { f = parts.len(); } parts.push(&e.kid); } } parts.extend(new_edges.iter());
              let cand: Vec<usize> = (0..parts.len()).collect(); if !self.extend(&parts, &empty, &cand, usize::MAX, 0, f, &mut out, &mut left) { return false; } }
            let mut fresh: Vec<Sub> = out.into_iter().map(|((marks, pairs), surplus)| Sub { marks, pairs, surplus }).collect(); fresh.sort_by_key(|s| (-s.surplus, s.marks.len() + s.pairs.len())); let mut added = false;
            for x in fresh { let sg = sign(&x); if table.iter().any(|e| e.alive && e.sub.surplus >= x.surplus && e.sg & !sg == 0 && incl(&e.sub.marks, &x.marks) && incl(&e.sub.pairs, &x.pairs)) { continue; }
                for e in table.iter_mut() { if e.alive && e.sub.surplus <= x.surplus && sg & !e.sg == 0 && incl(&x.marks, &e.sub.marks) && incl(&x.pairs, &e.sub.pairs) { e.alive = false; } }
                let up = |m: &Mark| (m.0, m.1 + 1); let mut pairs: Vec<Pair> = x.pairs.iter().map(|p| norm(up(&p.0), up(&p.1), p.2)).collect(); pairs.sort(); let kid = Part { marks: x.marks.iter().map(up).collect(), pairs, val: x.surplus, single: false };
                todo.push(table.len()); table.push(Entry { sub: x, kid, sg, alive: true, done: false }); added = true; }
            if full && !added { return true; } if table.iter().filter(|e| e.alive).count() > 10000 { return false; } } }
}
/// part of a combination: the subtree of a child (marks as seen from the vertex) or a back edge that starts at the vertex (single)
struct Part { marks: Vec<Mark>, pairs: Vec<Pair>, val: i64, single: bool }
#[derive(Clone)]
struct Comb { marks: Vec<Mark>, inn: Vec<Pair>, crs: Vec<Pair>, val: i64 }
struct Entry { sub: Sub, kid: Part, sg: u64, alive: bool, done: bool }
fn sign(s: &Sub) -> u64 { let mut r = 0u64; for m in &s.marks { r |= 1 << ((m.0 * 5 + m.1 * 7) % 31); } for p in &s.pairs { r |= 1 << (31 + ((p.0).0 * 3 + (p.0).1 * 5 + (p.1).0 * 7 + (p.1).1 * 11 + p.2 * 13) % 33); } r }
fn norm(a: Mark, b: Mark, d: u32) -> Pair { if a <= b { (a, b, d) } else { (b, a, d) } }
fn incl<T: Ord>(a: &[T], b: &[T]) -> bool { a.len() <= b.len() && a.iter().all(|x| b.binary_search(x).is_ok()) }

fn die(m: &str) -> ! { eprintln!("REJECTED: {}", m); println!("REJECTED"); exit(1) }
fn main() {
    let args: Vec<String> = env::args().collect(); if args.len() < 2 { die("usage"); }
    if args[1] == "density" { // density B l1 l2 ...: can the program prove that graphs with these cycle lengths have at most B/1000 (v-1) edges outside a spanning tree?
        let v: Vec<usize> = args[2..].iter().map(|x| x.parse().unwrap_or_else(|_| die("number"))).collect(); if v.len() < 2 || v[1] < 3 || v.windows(2).skip(1).any(|w| w[0] >= w[1]) { die("lengths"); }
        let mut ok = vec![false; v[v.len() - 1] + 1]; for &c in &v[1..] { ok[c] = true; } if (Dens { ok, b: v[0] as i64 }).prove(&v[1..]) { println!("ACCEPTED density {:?}", v); return; } die("density"); }
    let txt = fs::read_to_string(&args[1]).unwrap_or_else(|_| die("file")); let mut lines = txt.lines();
    let head: Vec<&str> = lines.next().unwrap_or("").split_whitespace().collect(); if head.len() != 2 { die("header"); }
    let g: usize = head[1].parse().unwrap_or_else(|_| die("header")); if g < 5 { die("girth"); }
    let mut st0 = vec![0u8; g]; match head[0] { "G" => st0.push(1), "A" => {} _ => die("header") } // G: girth exactly g, A: girth at least g
    let mut stack = vec![Node { st: st0, block: None }]; let (mut nw, mut nt, mut nb, mut nx) = (0u64, 0u64, 0u64, 0u64); let mut seen: HashMap<Vec<usize>, (i64, i64)> = HashMap::new(); let mut minslack = 9.0f64;
    while let Some(st) = stack.pop() { let s = Spec::new(g, &st); let l = lines.next().unwrap_or_else(|| die("certificate ends early")); let f: Vec<&str> = l.split_whitespace().collect(); let num = |i: usize| -> i64 { f.get(i).and_then(|x| x.parse().ok()).unwrap_or_else(|| die("number")) };
        let clear = |st: &Vec<u8>, u: usize, v: usize| -> Vec<u8> { let mut a = st.clone(); while a.len() <= v { a.push(2); } for c in u..=v { if a[c] == 2 { a[c] = 0; } } a };
        let want = match f.first().copied().unwrap_or("") { "X" => 1, "B" | "S" => 2, "R" => 3, "T" => 4, "W" => 10, _ => 0 }; if f.len() != want { die("line"); }
        match f.first().copied().unwrap_or("") {
            "X" => { if !s.neg { die("budget not exceeded"); } nx += 1; }
            // B c: c absent / c present;  R u v: all undecided lengths of u..=v absent / at least one present;  S m: the block has a member <= m / has none
            "B" => { let c = num(1); if c < g as i64 || c > 100000 { die("branch"); } let c = c as usize; if s.neg || !s.block.is_empty() || s.at(c) != 2 { die("branch on a decided length"); } let a = clear(&s.st, c, c); let mut b = a.clone(); b[c] = 1; stack.push(Node { st: a, block: None }); stack.push(Node { st: b, block: None }); nb += 1; }
            "R" => { let (u, v) = (num(1), num(2)); if u < g as i64 || v <= u || v > 100000 || s.neg || !s.block.is_empty() { die("range"); } let (u, v) = (u as usize, v as usize); let mut b = s.st.clone(); while b.len() <= v { b.push(2); } stack.push(Node { st: clear(&s.st, u, v), block: None }); stack.push(Node { st: b, block: Some((u, v)) }); nb += 1; }
            "S" => { let m = num(1); if s.neg || s.block.is_empty() { die("split"); } let (u, v) = (s.block[0], s.block[s.block.len() - 1]); if m < u as i64 || m >= v as i64 { die("split"); } let m = m as usize; stack.push(Node { st: clear(&s.st, u, m), block: Some((m + 1, v)) }); stack.push(Node { st: s.st.clone(), block: Some((u, m)) }); nb += 1; }
            "T" => { let (z, j, be) = (num(1), num(2), num(3)); if j < 0 || be < 0 || j as usize > s.pres.len() { die("tag numbers"); } if s.neg { die("budget"); }
                if j > 0 { let p1 = closure(&s, j as usize).unwrap_or_else(|| die(&format!("closure {:?} {}", s.pres, j))); let e = seen.entry(p1.clone()).or_insert((i64::MAX, 0)); if be < e.0 { let mut ok = vec![false; p1.last().unwrap() + 1]; for &c in &p1 { ok[c] = true; } if !(Dens { ok, b: be }).prove(&p1) { die(&format!("density {:?} {}", p1, be)); } e.0 = be; } }
                if !tag_leaf(&s, z, j as usize, be) { die(&format!("tag {:?} {} {} {}", s.pres, z, j, be)); } nt += 1; }
            "W" => { if s.neg || !s.block.is_empty() { die("budget"); } for i in 1..10 { if num(i) < 0 || num(i) > 1 << 30 { die("walk numbers"); } } let q = WP { h0: num(1) as usize, t4: num(2) as usize, a1: num(3) as u32, a2: num(4) as u32, b4: num(5) as usize, e1: num(6) as u32, mm: num(7) as usize, e2: num(8) as u32, e3: num(9) as u32 }; let mut sl = 0.0; if !walk_leaf(&s, q, &mut sl) { die(&format!("walk {:?} {:?}", s.pres, q)); } minslack = minslack.min(sl); nw += 1; }
            _ => die("unknown line") } }
    if lines.next() != Some("E") || lines.next().is_some() { die("trailing data"); }
    println!("ACCEPTED {} {} branches {} tag {} walk {} over budget {} density lists {} least walk slack {:.2e}", head[0], g, nb, nt, nw, nx, seen.len(), minslack);
}
