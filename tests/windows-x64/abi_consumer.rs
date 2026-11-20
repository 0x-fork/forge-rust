use abi_provider::*;

fn main() {
    let record = core::hint::black_box(records as extern "C" fn(Three, Large, f64, u64, Three) -> Large);
    assert_eq!(record(Three([1, 3, 5]), Large([17, 19, 23]), 7.5, 29, Three([2, 4, 8])), Large([22, 36, 27]));
    let x = core::hint::black_box(0x7766_5544_3322_1100_ffee_ddcc_bbaa_9988u128);
    assert_eq!(wide_c(x, !x), x.rotate_left(33) ^ !x);
    assert_eq!(wide_rust(7, 11, 13, x, 17), (x + 31).rotate_left(11) ^ 17);
    assert_eq!(pair("windows", 3), "dows");
    unsafe { WORDS[2] += WORDS[0]; assert_eq!(WORDS[2], 24); }
    assert_eq!(bump(), 8);
    std::thread::spawn(|| unsafe {
        let initial = COUNTER;
        assert_eq!(initial, 7);
        COUNTER += 3;
        assert_eq!(bump(), 11);
    }).join().unwrap();
    assert_eq!(bump(), 9);
    println!("ABI and statics matched");
}
