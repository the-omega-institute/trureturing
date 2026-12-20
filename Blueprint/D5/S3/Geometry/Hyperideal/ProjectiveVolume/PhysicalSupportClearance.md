# Exact radial support clearance and longitudinal interpolation

## Abstract

Exact radial support clearance and longitudinal interpolation.

**Theorem 1.1 (Sharp clearance over the full rest-frame tangent sphere).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.rest_sphere_clearance`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.rest_sphere_clearance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let h>0, r≥0 and let the spatial normal N in R³ satisfy Σ N_i²=1+h². Every unit tangent direction w has signed support h cosh(r)+(Σ w_i N_i)sinh(r)>0 exactly when sinh(r)<h. The lower value is attained by w=−N/sqrt(1+h²).

**Theorem 1.2 (Positive endpoint supports control every interpolated position).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.interpolated_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.interpolated_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m≥0, h₀,h₁≥m, u,v≥0 and u+v>0, the sinh-weighted interpolation (sinh(v)h₀+sinh(u)h₁)/sinh(u+v) is at least m/cosh((u+v)/2). The full sphere minimizing direction gives zero at sinh(r)=h, where strict clearance fails. This estimates the actual support whenever the prescribed rest-frame and axial coordinates have been constructed.

**Theorem 1.3 (Equal positive-length endpoint supports have their exact minimum at mid-interval).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.equal_endpoint_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.equal_endpoint_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m≥0 and half-length a>0, the least value of the equal-endpoint sinh interpolation over all u,v≥0 with u+v=2a is m/cosh(a). The midpoint u=v=a attains it.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.equal_endpoint_minimum`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.interpolated_margin`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.rest_sphere_clearance`
