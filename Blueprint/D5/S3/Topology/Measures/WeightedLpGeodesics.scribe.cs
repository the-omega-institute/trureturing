using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class WeightedLpGeodesicsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite weighted splitting produces exact constant-speed paths on native Lp classes.",
        H("Weighted integral-power geodesics"),
        Blocks(
            Describe.Lean(DescribeId.Create("weighted-atomlessness"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/WeightedLpGeodesics.isAtomless_withDensity_of_finite"),
                H("Finite densities inherit genuine splitting"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X be an arbitrary measurable space and mu any measure. Assume SplitsFiniteSets mu: each measurable C of finite positive mu-mass contains a measurable B with zero less than mu(B) less than mu(C). "
                        + "For every genuinely measurable extended nonnegative density w with finite integral, the measure nu=mu.withDensity(w) is atomless in the positive-set splitting sense of AtomlessMassPort. "
                        + "No ambient semifiniteness, sigma-finiteness, completeness or measurable singleton hypothesis is used. Zero measures and zero densities are included, and w may take the value infinity.")),
                    Paragraph(Text(
                        "For a positive nu-mass set s, some lower level C=s intersect {w at least 1/(n+1)} has positive nu-mass. These countably many levels cover every point where w is positive, while the zero-density set has zero nu-mass. "
                        + "If nu(C) is already strictly below nu(s), C is the required split. Otherwise the positive lower density and finite nu(C) force C to have finite positive original mu-mass. "
                        + "Split C using the ambient hypothesis. The same lower bound makes both B and C minus B positive for nu. Finite additivity then gives zero less than nu(B) less than nu(C)=nu(s). "
                        + "Every density identity is applied to an explicitly measurable set, so no SFinite premise is introduced.")),
                    Paragraph(Text(
                        "Weighted atomlessness is classical; compare Fremlin, Measure Theory, volume 2, 234N(f), and the exact finite-mass selection in 215D. "
                        + "Those treatments of indefinite-integral measures and their completions must be distinguished from the statement here, which stays on the original sigma-algebra."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integral-power-path"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/WeightedLpGeodesics.exists_constant_speed_path"),
                H("An exact path on the almost-everywhere quotient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let E be any normed additive commutative group, and let p be an extended nonnegative real number with zero less than p at most one. "
                        + "PowerLp E p mu wraps the existing native Lp E p mu almost-everywhere classes. Its distance is the real value of the finite nonnegative integral of enorm(f-g) to the real power p. "
                        + "The quantity powerMass is this extended nonnegative integral before conversion to a real number. Native MemLp makes it finite. The pinned inhmgELpNorm_eq_lintegral identifies it with the inhomogeneous Lp quantity, and inhmgELpNorm_add_le supplies the triangle inequality. "
                        + "A zero distance forces equality almost everywhere, hence equality of the native classes. This constructs a genuine MetricSpace on the wrapper for the entire exponent range, including p=1.")),
                    Paragraph(Text(
                        "Under SplitsFiniteSets mu, every f and g in this same metric carrier admit one Path gamma from f to g such that, for all unit-interval parameters s and t, "
                        + "dist(gamma(s),gamma(t))=abs(s-t)*dist(f,g). Path source and target are literal equalities of quotient elements. Equal endpoints are included.")),
                    Paragraph(Text(
                        "Use the native strongly measurable representatives to define w(x)=enorm(g(x)-f(x)) to the power p. This density is genuinely measurable and has finite integral. "
                        + "Weighted atomlessness and AtomlessNestedCuts.exists_nested_cuts produce a single compatible family F with F(0) empty, F(1) the whole space, and nu.real(F(s) symmetric-difference F(t))=abs(s-t)*nu.real(univ). "
                        + "At time t take the native class of f plus the indicator of F(t) times the difference g-f, where indicator means restriction of the function, not scalar multiplication in E. "
                        + "Indicator, subtraction and addition preserve MemLp. Almost-everywhere equality between these functions and their chosen native representatives transfers the exact integral identity to the wrapper metric. "
                        + "The resulting distance formula proves Lipschitz continuity with constant dist(f,g), so the switched classes form the asserted Path. No real scalar action on E is required.")),
                    Paragraph(Text(
                        "In particular E may be the integer additive group. Taking p=1/2 and mu the restriction of real Lebesgue measure to [0,1] gives the same exact path theorem for integer-valued almost-everywhere classes. "
                        + "The path changes the measurable region on which one integer-valued function is replaced by the other; it never interpolates their values by real scalar multiplication. "
                        + "No algorithmic selection or literature-originality claim is made."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("lebesgue-finite-splitting"),
                DeclarationHandle.Create("D5/S3/Topology/Measures/WeightedLpGeodesics.splitsFiniteSets_restrict_volume"),
                H("A genuine splitter for restricted real Lebesgue measure"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every set A of real numbers, real Lebesgue measure restricted to A satisfies SplitsFiniteSets. "
                        + "Given a measurable C of finite positive restricted mass m, set r=m/2 using the positive finite real mass. "
                        + "The intervals (q,q+r), indexed by rational q, cover the real line. Some intersection of C with one of these intervals has positive restricted mass, since a countable union of null intersections would make C null. "
                        + "Each intersection has restricted mass at most the Lebesgue length r, which is strictly below m. It is therefore a measurable strict positive split. "
                        + "This argument supplies the finite-set hypothesis used in the integer-valued application."))),
                DescribeRole.Theorem))));
}
