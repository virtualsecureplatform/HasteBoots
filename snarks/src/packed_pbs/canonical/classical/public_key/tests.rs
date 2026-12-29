use super::*;
use algebra::Basis;
use lattice::NTTRLWE;

#[test]
fn key_dimensions_and_boundary_coordinates() {
    let rot = Basis::<Goldilocks>::new(8);
    let sw = Basis::<Goldilocks>::new(5);
    let mut br = vec![NTTRGSW::zero(1024, rot); 728];
    let mut ks = [NTTGadgetRLWE::zero(1024, sw)];
    assert!(valid_key(&br, &ks));
    assert!(!valid_key(&br[..727], &ks));
    assert!(!valid_key(&br, &[]));
    assert!(!valid_key(&br, &[ks[0].clone(), ks[0].clone()]));
    assert!(!valid_key(&br, &[NTTGadgetRLWE::zero(1024, rot)]));
    assert!(!valid_key(&br, &[NTTGadgetRLWE::zero(1023, sw)]));
    assert!(!valid_gadget(&ks[0], 5, 12));
    assert!(!valid_gadget(&ks[0], 8, 13));

    for right in [false, true] {
        let g = if right {
            br[727].c_m_mut()
        } else {
            br[727].c_neg_s_m_mut()
        };
        *g.iter_mut().last().unwrap() = NTTRLWE::zero(1025);
        assert!(!valid_key(&br, &ks));
        let g = if right {
            br[727].c_m_mut()
        } else {
            br[727].c_neg_s_m_mut()
        };
        let mut ct = NTTRLWE::zero(1024);
        ct.a_mut_slice()[1023] = Goldilocks::new(10 + u64::from(right));
        ct.b_mut_slice()[1023] = Goldilocks::new(20 + u64::from(right));
        *g.iter_mut().last().unwrap() = ct;
        assert!(valid_key(&br, &ks));
    }

    for right in [false, true] {
        for b in [false, true] {
            assert_eq!(
                rotation_cell(&br, 727, right, 7, b, 1023).value(),
                (if b { 20 } else { 10 }) + u64::from(right)
            );
            assert_eq!(rotation_cell(&br, 0, right, 7, b, 1023).value(), 0);
            assert_eq!(rotation_cell(&br, 727, right, 6, b, 1023).value(), 0);
            assert_eq!(rotation_cell(&br, 727, right, 7, b, 0).value(), 0);
        }
    }
    let ct = ks[0].iter_mut().last().unwrap();
    ct.a_mut_slice()[1023] = Goldilocks::new(31);
    ct.b_mut_slice()[1023] = Goldilocks::new(32);
    assert_eq!(switch_cell(&ks, 12, false, 1023).value(), 31);
    assert_eq!(switch_cell(&ks, 12, true, 1023).value(), 32);
    assert_eq!(switch_cell(&ks, 11, true, 1023).value(), 0);
    assert_eq!(switch_cell(&ks, 12, false, 0).value(), 0);
}

#[test]
fn gate_windows() {
    for n in [0, 1, 2, 3, 1023, 1024, 1025, usize::MAX] {
        assert_eq!(pq128_gate_count(n, false), (1..=1024).contains(&n));
        assert_eq!(pq128_gate_count(n, true), (2..=1024).contains(&n));
    }
}
