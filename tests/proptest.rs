use core::time::Duration;
use proptest::prelude::*;
use sans_io_time::Instant;
use test_strategy::proptest;

const NANOS_PER_SEC: i128 = 1_000_000_000;

#[proptest]
fn nanos_roundtrip(nanos: i64) {
    prop_assert_eq!(Instant::from_nanos(nanos).as_nanos(), nanos);
}

#[proptest]
fn secs_and_subsec_nanos_recombine(#[strategy(instant())] i: Instant) {
    prop_assert!(i.subsec_nanos().abs() < 1_000_000_000);
    prop_assert!(
        i.secs() == 0 || i.subsec_nanos() == 0 || i.secs().signum() == i.subsec_nanos().signum()
    );
    prop_assert_eq!(
        i128::from(i.secs()) * NANOS_PER_SEC + i128::from(i.subsec_nanos()),
        i128::from(i.as_nanos())
    );
}

#[proptest]
fn ordering_follows_nanos(#[strategy(instant())] a: Instant, #[strategy(instant())] b: Instant) {
    prop_assert_eq!(a.cmp(&b), a.as_nanos().cmp(&b.as_nanos()));
    prop_assert_eq!(a == b, a.as_nanos() == b.as_nanos());
}

#[test]
fn zero_is_zero_nanos() {
    assert_eq!(Instant::ZERO, Instant::from_nanos(0));
}

#[proptest]
fn duration_since(#[strategy(instant())] a: Instant, #[strategy(instant())] b: Instant) {
    let distance = i128::from(a.as_nanos()) - i128::from(b.as_nanos());
    let expected = u64::try_from(distance).ok().map(Duration::from_nanos);

    prop_assert_eq!(a.checked_duration_since(b), expected);

    let saturated = expected.unwrap_or(Duration::ZERO);
    prop_assert_eq!(a.saturating_duration_since(b), saturated);
    prop_assert_eq!(a.duration_since(b), saturated);
    prop_assert_eq!(a - b, saturated);
}

#[proptest]
fn checked_add_and_sub(#[strategy(instant())] i: Instant, #[strategy(duration())] d: Duration) {
    let d_nanos = i128::try_from(d.as_nanos()).unwrap();

    prop_assert_eq!(i.checked_add(d), offset(i, d_nanos));
    prop_assert_eq!(i.checked_sub(d), offset(i, -d_nanos));
}

#[proptest]
fn operators_match_checked(#[strategy(instant())] i: Instant, #[strategy(duration())] d: Duration) {
    match i.checked_add(d) {
        Some(sum) => {
            prop_assert_eq!(i + d, sum);
            prop_assert_eq!(add_assign(i, d), sum);
        }
        None => {
            prop_assert!(panics(move || i + d));
            prop_assert!(panics(move || add_assign(i, d)));
        }
    }

    match i.checked_sub(d) {
        Some(difference) => {
            prop_assert_eq!(i - d, difference);
            prop_assert_eq!(sub_assign(i, d), difference);
        }
        None => {
            prop_assert!(panics(move || i - d));
            prop_assert!(panics(move || sub_assign(i, d)));
        }
    }
}

#[proptest]
fn add_then_sub_roundtrips(#[strategy(instant())] i: Instant, #[strategy(duration())] d: Duration) {
    if let Some(sum) = i.checked_add(d) {
        prop_assert_eq!(sum.checked_sub(d), Some(i));
        prop_assert_eq!(sum.duration_since(i), d);
    }
}

#[cfg(feature = "std")]
mod std_conversions {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[proptest]
    fn to_std_adds_to_base(#[strategy(bounded_nanos())] nanos: i64) {
        let base = std::time::Instant::now();
        let std_instant = Instant::from_nanos(nanos).to_std(base);

        prop_assert_eq!(
            std_instant.duration_since(base),
            Duration::from_nanos(nanos as u64)
        );
    }

    #[proptest]
    fn to_system_adds_to_base(#[strategy(bounded_nanos())] nanos: i64) {
        let base = SystemTime::now();
        let sys_time = Instant::from_nanos(nanos).to_system(base);

        prop_assert_eq!(
            sys_time.duration_since(base).unwrap(),
            Duration::from_nanos(nanos as u64)
        );
    }

    #[proptest]
    fn unix_epoch_roundtrip(#[strategy(bounded_nanos())] nanos: i64) {
        let sys_time = UNIX_EPOCH + Duration::from_nanos(nanos as u64);
        let instant = Instant::from_system_unix_epoch(sys_time);

        prop_assert_eq!(instant, Instant::from_nanos(nanos));
        prop_assert_eq!(instant.to_system(UNIX_EPOCH), sys_time);
    }

    /// Up to about 100 years, so adding to a platform clock never overflows.
    fn bounded_nanos() -> impl Strategy<Value = i64> {
        0..100 * 365 * 24 * 3600 * 1_000_000_000i64
    }
}

fn instant() -> impl Strategy<Value = Instant> {
    any::<i64>().prop_map(Instant::from_nanos)
}

fn duration() -> impl Strategy<Value = Duration> {
    prop_oneof![
        (any::<u64>(), 0..1_000_000_000u32).prop_map(|(s, n)| Duration::new(s, n)),
        any::<u64>().prop_map(Duration::from_nanos),
    ]
}

/// The exact result of `instant + offset`, if it fits into an [`Instant`].
fn offset(instant: Instant, offset: i128) -> Option<Instant> {
    let nanos = i64::try_from(i128::from(instant.as_nanos()) + offset).ok()?;

    Some(Instant::from_nanos(nanos))
}

fn panics<T>(f: impl FnOnce() -> T + std::panic::UnwindSafe) -> bool {
    std::panic::catch_unwind(f).is_err()
}

fn add_assign(mut i: Instant, d: Duration) -> Instant {
    i += d;
    i
}

fn sub_assign(mut i: Instant, d: Duration) -> Instant {
    i -= d;
    i
}
