//! Emit the public Protocol 13 descriptor and its framed profile identifier.
//! This does not sample a key or run the prover.
use algebra::{Goldilocks as F, GoldilocksExtension4 as E};
use pcs::classical_profile::{Backend, ClassicalProfile, HashSuite, Role, Specification};
use snarks::packed_pbs::Config;

fn main() {
    let dims = Config::new::<F>(1024, 728, 8, 5, 1, 1)
        .unwrap()
        .variables(4)
        .unwrap();
    let profile = ClassicalProfile::new_atomic_columns::<F, E>(Specification {
        backend: Backend::Whir,
        roles: dims.map(|num_vars| Role {
            num_vars,
            width: 4,
            queries: 106,
            left_vars: None,
            block_width: None,
        }),
        blowup: 4,
        fragment_vars: None,
    })
    .unwrap()
    .with_hash_suite(HashSuite::Shake256)
    .whir_parameters_with_pow_bits::<F, E>(18)
    .unwrap();
    let p = profile.profile();
    let bytes = bincode::serde::encode_to_vec(p, bincode::config::standard()).unwrap();
    println!("{bytes:?}");
    println!("{:?}", p.id().0);
    let lift = pcs::whir::LiftParameters::<F, E>::new(21, 3, 4, 106)
        .unwrap()
        .with_pow_bits(18)
        .unwrap();
    println!("{:?}", lift.context::<pcs::utils::hash::Shake256Hash>().0);
    let aux = snarks::zk_aux::aux_whir_params::<F, E>(15, 4, 106, 18).unwrap();
    println!("{:?}", aux.context::<pcs::utils::hash::Shake256Hash>().0);
    for role in profile.roles() {
        println!(
            "{:?}",
            role.context_digest::<pcs::utils::hash::Shake256Hash>().0
        );
        println!(
            "{:?}",
            role.whir().context::<pcs::utils::hash::Shake256Hash>().0
        );
    }
}
