using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.DecisionRisk;

internal sealed class OctaveSelectorStabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.";
    private static Formula V(string name) => F.Id(name);
    private static Formula Risk() => Seq(Delta);
    private static Formula Distance() => V("D");
    private static Formula Power(Formula value, byte exponent) => Seq(value, Caret, Grp(D(exponent)));
    private static Formula Ratio(byte[] numerator, byte[] denominator) => Seq(Frac, Grp(D(numerator)), Grp(D(denominator)));

    private static Formula Calibrated(Formula left, Formula right) => Seq(V("C"), Open, left, Comma, right, Close);
    private static Formula EveryCalibratedRule(Formula endpoints) => Seq(Forall, Sp, endpoints, Comma, Sp,
        Forall, Sp, V("t"), Sp, InMacro, Sp, Calibrated(V("a"), V("b")), Comma, Sp);
    private static Formula Endpoints() => Seq(V("a"), Comma, V("b"), Sp, InMacro, Sp, Mathbb, Grp(V("R")));

    private static Formula Width() => Seq(Open, V("b"), Minus, V("a"), Close);
    private static Formula Shifted(string v) => Seq(Open, V(v), Plus, Ratio([1],[2]), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Put J=[1/2,1] and use restricted Lebesgue measure. A rule t is almost everywhere strongly measurable and takes values in [0,1] almost everywhere. Write Mₙ for its unnormalised xⁿ moment. For any real endpoints a,b let I be the indicator of [a,b], evaluated on J. Let C(a,b) be the class of admissible rules t with the same mass M₀ and quadratic moment M₂ as I. Write D for the integral of |t−I| on J and Δ=M₄(t)−M₄(I). Put h=1/2, m=(a+b)/2, and K=min((h+a)(h+b)(b−h), (m+a)(m+b)(b−a)/2). The quartic risk deficit measures how closely the rule is determined at the extremum.",
        H("Recovering the extremal octave decision rule"),
        Blocks(
            Describe.Lean(DescribeId.Create("quartic-stability"), DeclarationHandle.Create(Prefix+"selector_quartic_stability"),
                H("A quartic deficit bounds the distance to the extremizer"),
                StatementSource.FromAuthor(Disp(Seq(EveryCalibratedRule(Seq(Ratio([1],[2]), Sp, Le, Sp, V("a"), Sp, Le, Sp, V("b"))), Sp, Frac, Grp(Shifted("a"), Shifted("b"), Width(), Power(Distance(),2)), Grp(D(1,6)), Sp, Le, Sp, Risk()))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For h≤a≤b, both entries defining K are at least (h+a)(h+b)(b−a)/2. Substitution gives the original coefficient. The declaration retains the original endpoint arguments for callers."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quartic-stability-all-endpoints"), DeclarationHandle.Create(Prefix+"selector_quartic_stability_all_endpoints"),
                H("A quartic deficit bounds the distance to the extremizer"),
                StatementSource.FromAuthor(Disp(Seq(EveryCalibratedRule(Endpoints()), Sp, Frac, Grp(V("K"), Power(Distance(),2)), Grp(D(8)), Sp, Le, Sp, Risk()))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Suppose h≤a<b. The product P(x)=(x²−a²)(x²−b²) changes sign at the two endpoints. Calibration cancels its lower terms and gives Δ=∫|P||t−I|. Factor |P| into the distance to the nearer endpoint and F(x)=(x+a)(x+b)max(|x−a|,|x−b|). From h to m the latter factor is the concave cubic (x+a)(b²−x²), whose minimum is attained at h or m. Beyond m all three positive factors increase. Hence K is the minimum of F on the half-line x≥h.")),
                    Paragraph(Text("Put g(x)=|t(x)−I(x)|. Then 0≤g≤1 and its mass is D. A neighborhood of radius s around the two endpoints covers at most 4s of length. Integrating the surviving mass D−4s for 0≤s≤D/4 gives an eighth of D² as a lower bound for the distance-weighted integral. Equivalently, the proof integrates two triangular functions, each of area (D/4)². When b=a+1/4 and a≥h, both candidates for K increase with a. At a=h they are 5/16 and 99/512, so every such band gives Δ≥99D²/4096. Equality of the pointwise factor occurs at a=h and x=5/8. A written threshold argument for h≤a<b≤1 gives the stronger integrated bound Δ≥ab(b−a)D²/2. For an interior band of width 1/4, equality can hold at positive D for its own coefficient ab(b−a)/2. For a>1/2 this coefficient exceeds 3/64. At a=1/2 calibration forces D=0. Along interior equality cases with a decreasing to 1/2 and D decreasing to zero, the ratio Δ/D² tends to 3/64, the sharp uniform infimum. The Lean theorem displayed here proves the pointwise-method coefficient. The written proof is given at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7306211370. Under the uniform probability measure 2 dx on J both the expected loss and the mean absolute rule difference carry the factor two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quartic-equality"), DeclarationHandle.Create(Prefix+"quartic_equality_iff"),
                H("The extremal rule is unique almost everywhere"),
                StatementSource.FromAuthor(Disp(Seq(EveryCalibratedRule(Seq(V("a"), Sp, Ge, Sp, Ratio([1],[2]), Comma, Sp, V("b"), Sp, InMacro, Sp, F.Mathbb, Grp(V("R")))), Risk(), Sp, Eq, Sp, D(0), Sp, Iff, Sp, V("t"), Sp, Eq, Sp, V("I"), Sp, F.Text, Grp(V("almost"),Sp,V("everywhere"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Specializing uniqueness to a≥h gives the original signature with its explicit lower endpoint bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quartic-equality-all-endpoints"), DeclarationHandle.Create(Prefix+"quartic_equality_iff_all_endpoints"),
                H("The extremal rule is unique almost everywhere"),
                StatementSource.FromAuthor(Disp(Seq(EveryCalibratedRule(Endpoints()), Risk(), Sp, Eq, Sp, D(0), Sp, Iff, Sp, V("t"), Sp, Eq, Sp, V("I"), Sp, F.Text, Grp(V("almost"),Sp,V("everywhere"))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For h<a<b the positive coefficient makes the L¹ distance vanish at equality. A reversed or singleton band has zero mass, so its only calibrated rule is zero almost everywhere. For a≤h put c=max(b,h). The product (x²−c²)(t−I) is nonnegative on J and has integral zero by calibration. Its first factor vanishes at most at the single point c on J. Thus the two calibrated moments alone force t=I almost everywhere in this case, and both D and Δ vanish. A nonnegative integrable function of integral zero vanishes almost everywhere for restricted Lebesgue measure on J. The reverse direction follows by integrating two almost everywhere equal functions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quartic-sharp-order"), DeclarationHandle.Create(Prefix+"quadratic_order_attained"),
                H("Exact exchanges attain the quadratic order"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, D(0), Sp, Le, Sp, Varepsilon, Sp, Le, Sp, Ratio([3],[4,4]), Comma, Sp,
                    Exists, Sp, V("t"), Sp, InMacro, Sp, Calibrated(Ratio([2,5],[4,4]), Ratio([9],[1,1])), Colon, Sp,
                    Distance(), Eq, Ratio([1,1],[3]), Varepsilon, Sp, Land, Sp, Risk(), Eq,
                    Ratio([1,5,2,5],[1,9,3,6]), Power(Varepsilon,2), Minus, Ratio([2,5],[7,2]), Power(Varepsilon,4)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For the interior reference band [25/44,9/11], every 0≤ε≤3/44 admits a selector of the same mass and second moment with the displayed distance and deficit. Move a strip of width ε across the left endpoint and one of width 5ε/6 across the right endpoint in the opposite direction. The quadratic shifts cancel because (9/11)(5/6)²=25/44. Direct integration of the three remaining selected intervals gives the two exact polynomials.")),
                    Paragraph(Text("The ratio Δ/D² tends to 13725/234256 as ε decreases to zero. In particular an estimate Δ≥C Dᵖ with p<2 fails for every C>0. At ε=3/44 the left strip reaches 1/2 and the polynomials give D=1/4 and Δ=109575/29984768. The clipped rule has mass below 1/4 for 3/44<ε<12/55. The middle strip empties at 3/22, where the mass starts rising again. At and beyond 12/55 the two outside strips cover the complement on J and have total mass 1/4, with excess quadratic moment 189/3872. The observation model and its fixed-mass feasibility theorem come from https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7301964333 and https://github.com/the-omega-institute/trureturing/pull/37225."))), DescribeRole.Theorem))));
}
