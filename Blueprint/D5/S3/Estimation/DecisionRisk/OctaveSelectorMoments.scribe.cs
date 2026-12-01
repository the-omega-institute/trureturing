using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.DecisionRisk;

internal sealed class OctaveSelectorMomentsDocument : IScribeDocumentDefinition
{
    private static Formula V(string name) => F.Id(name);
    private static Formula Moment(byte degree) => Seq(V("M"), Underscore, Grp(D(degree)), Open, V("t"), Close);
    private static Formula Ratio(byte[] numerator, byte[] denominator) =>
        Seq(Frac, Grp(D(numerator)), Grp(D(denominator)));

    private static Formula Reals() => Seq(Mathbb, Grp(V("R")));
    private static Formula Width() => Seq(V("W"), Underscore, Grp(V("e")), Open, V("m"), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let A consist of the almost everywhere strongly measurable selectors t on J=[1/2,1] with 0 ≤ t ≤ 1 almost everywhere for restricted Lebesgue measure. Write Mₙ(t) for the integral of xⁿt(x) over J, and set L(q)=(15680q²+280q−1)/8928. For every pair of real coordinates (q,z), the following equivalence gives the attainable region.",
        H("The feasible region for erased-height clock moments"),
        Blocks(Describe.Lean(
            DescribeId.Create("octave-selector-moments"),
            DeclarationHandle.Create("D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_moments"),
            H("A sharp pair of moment coordinates"),
            StatementSource.FromAuthor(Disp(Seq(
                Open, Exists, Sp, V("t"), Sp, InMacro, Sp, V("A"), Comma, Sp,
                Open, Moment(0), Comma, Moment(2), Comma, Moment(4), Close, Sp, Eq, Sp,
                Open, Ratio([1], [4]), Comma, Ratio([7], [2,4]), V("q"), Comma, Ratio([3,1], [1,6,0]), V("z"), Close, Close,
                Sp, Iff, Sp, Ratio([1,9], [5,6]), Sp, Le, Sp, V("q"), Sp, Le, Sp, Ratio([3,7], [5,6]),
                Sp, Land, Sp, V("L"), Open, V("q"), Close, Sp, Le, Sp, V("z"), Sp, Le, Sp,
                D(1), Minus, V("L"), Open, D(1), Minus, V("q"), Close))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("In the height-erased clock experiment a controller chooses an outer radius with conditional probability t(x) at scaled height x. The raw limiting height law is x⁻² dx. Weighting by x² and normalizing gives the second-moment-weighted law 2 dx. Under that law, with action d equal to 1 for the outer radius and 0 otherwise, E[d]=2M₀(t) and E[x²d]=2M₂(t) specify the calibrated rules. The loss x⁴d has risk E[x⁴d]=2M₄(t). Optimizing this bounded loss over the calibrated rules gives the two endpoints. The factors 7/24 and 31/160 are the full-panel integrals of x² and x⁴. The experiment reads q and z as the fourth and sixth clock coordinates after the second is matched.")),
                Paragraph(Text("First place the available quarter mass in [1/2,3/4] to minimize M₂. The sign of x²−(3/4)² certifies this minimum. The complementary rule t↦1−t gives the upper q bound.")),
                Paragraph(Text("For a fixed feasible q, set u=√(7q/6−1/192). The interval [u−1/8,u+1/8] stays inside the octave. Its indicator has the required mass and second-degree moment. Its fourth-degree moment is (31/160)L(q). For its two endpoints a and b, the polynomial (x²−a²)(x²−b²) is nonpositive inside the interval and nonnegative outside. The indicator minimizes the integral against this polynomial among all selectors. Matching M₀ and M₂ cancels the lower terms, leaving the asserted sharp fourth-degree bound.")),
                Paragraph(Text("The complement of the lower extremizer for 1−q gives the upper extremizer for q. A convex mixture of the two selectors attains any intermediate z while preserving mass and M₂. At a collapsed slice take the common endpoint directly. For example at q=z=1/2 the constant selector one half has M₂=7/48 and M₄=31/320. A readout that repeats the quadratic channel in place of the quartic channel misses this attainable pair.")),
                Paragraph(Text("For the clock application with leg ratio r, write dᵣ=2r/(1+r²). The model gives q=1/2−dᵣ/4 and z=1/2−3dᵣ/[2(3+dᵣ²)]. At r=14/5 the target (151/442,73303/332246) exceeds the upper quartic bound. At r=3 the target (7/20,13/56) lies between 1121/4960 and 1179/4960. These are applications to the limiting octave. The independent-flip extension uses the same height-dependent decision rule with two decoder rates. The fixed-mass experiment and the decoder follow-up appear in the omega-unification research discussion at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7301964333 and https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7302372356."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("octave-variable-mass"),
            DeclarationHandle.Create("D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_variable_moments"),
            H("A selector of prescribed mass"),
            StatementSource.FromAuthor(Disp(Seq(
                Forall, Sp, V("m"), Sp, InMacro, Sp, Open, D(0), Comma, D(1), Close, Comma, Sp,
                Forall, Sp, V("q"), Comma, V("z"), Sp, InMacro, Sp, Reals(), Comma, Sp,
                Open, Exists, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("A"), Comma, Sp,
                F.Id("N"), Open, F.Id("t"), Close, Sp, Eq, Sp,
                Open, F.Id("m"), Comma, F.Id("q"), Comma, F.Id("z"), Close, Close, Sp, Iff, Sp,
                F.Id("Q"), Underscore, Grp(Minus), Open, F.Id("m"), Close, Sp, Le, Sp, F.Id("q"), Sp, Le, Sp,
                F.Id("Q"), Underscore, Grp(Plus), Open, F.Id("m"), Close, Sp, Land, Sp,
                F.Id("B"), Open, F.Id("m"), Comma, F.Id("q"), Close, Sp, Le, Sp, F.Id("z"), Sp, Le, Sp,
                D(1), Minus, F.Id("B"), Open, D(1), Minus, F.Id("m"), Comma, D(1), Minus, F.Id("q"), Close))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let A be the admissible selectors and N(t)=(2M₀(t),(24/7)M₂(t),(160/31)M₄(t)). For 0<m<1 set ℓ=m/2. We seek a selector t with M₀(t)=ℓ, M₂(t)=(7/24)q and M₄(t)=(31/160)z. An interval of length ℓ at the left or right end of the octave gives Q₋(m)=((1/2+ℓ)³−1/8)/(7/8) and Q₊(m)=(1−(1−ℓ)³)/(7/8). A selector exists exactly when Q₋(m)≤q≤Q₊(m) and the two quartic bounds in the display hold.")),
                Paragraph(Text("At fixed q the minimizing interval has center √v, where v=7q/(12m)−ℓ²/12. Its normalized quartic moment is B(m,q)=(160/31)ℓ(v²+ℓ²v/2+ℓ⁴/80). The bounds on q place both endpoints in the octave. For endpoints a and b the sign of (x²−a²)(x²−b²) compares this interval against every selector with the same mass and quadratic moment. Applying that bound to the complementary selector gives the upper boundary. Convex mixtures attain the intermediate quartic moments."))),
            DescribeRole.Theorem),
        Paragraph(Text("Write e for the independent bit-flip probability η. For 0≤η<1/2 and 0<m<1, among ordered rates whose output at encoder mean m is 1/2, the largest decoder slope is Wη(m)=(1/2)/(max(m,1−m)+η/(1−2η)), written Wₑ(m) in the display.")),
        Describe.Lean(
            DescribeId.Create("noisy-octave-decoder"),
            DeclarationHandle.Create("D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.noisy_octave_decoder"),
            H("Which two-rate decoder can match all three readouts?"),
            StatementSource.FromAuthor(Disp(Seq(
                Forall, Sp, V("e"), Sp, InMacro, Sp, OpenBracket, D(0), Comma, D(1), Slash, D(2), Close, Comma, Sp,
                Forall, Sp, V("x"), Comma, V("y"), Sp, InMacro, Sp, Reals(), Comma, Sp,
                Open,
                Open, Exists, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("A"), Comma, Sp,
                Exists, Sp, Open, F.Id("p"), Underscore, Grp(D(0)), Comma, F.Id("p"), Underscore, Grp(D(1)), Close,
                Sp, InMacro, Sp, F.Id("P"), Comma, Sp, F.Id("D"), Underscore, Grp(V("e")), Open,
                F.Id("t"), Comma, F.Id("p"), Underscore, Grp(D(0)), Comma, F.Id("p"), Underscore, Grp(D(1)), Close,
                Sp, Eq, Sp, Open, D(1), Slash, D(2), Comma, D(1), Slash, D(2), Plus, F.Id("x"), Comma, D(1),
                Slash, D(2), Plus, F.Id("y"), Close, Close, Sp, Iff, Sp, Exists, Sp, F.Id("m"),
                Sp, InMacro, Sp, Open, D(0), Comma, D(1), Close, Comma, Sp, F.Id("R"), Open, F.Id("m"),
                Comma, F.Id("m"), Plus, F.Id("x"), Slash, Width(), Comma, F.Id("m"), Plus, F.Id("y"), Slash, Width(), Close, Close))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("A binary channel flips the outgoing bit independently with probability 0≤η<1/2. The ordered rates belong to P={(p₀,p₁): 0≤p₀≤p₁≤1}. On receiving zero or one the decoder selects the outer radius with probability p₀ or p₁, respectively. For input fraction u its response is p₀+(p₁−p₀)(η+(1−2η)u). Swapping both bit labels handles the opposite rate ordering. For this fixed η, the vector Dₑ(t,p₀,p₁) applies that response to each coordinate of N(t). The output action is the selected radius, and its three weighted risks are the quantities being matched.")),
                Paragraph(Text("Fix any real offsets x and y. The three decoded fractions can equal 1/2, 1/2+x, and 1/2+y exactly when some 0<m<1 satisfies the moment bounds on the right of the display. Here R is the moment region of the preceding theorem and we abbreviate Wη(m) by W for this fixed mass. The first target fixes the intercept at 1/2−wm for slope w=(1−2η)(p₁−p₀). The two rate bounds give w≤W. Mixing an encoder of slope w with the constant m, with weight w/W on the original encoder, preserves all three responses at slope W. Conversely the interval construction supplies an encoder, and the rates p₀=1/2−W(m+η/(1−2η)) and p₁=1/2+W(1−m+η/(1−2η)) attain that slope. At mass 0 or 1 all three normalized coordinates equal the mass, so both offsets vanish. The constant selector one half attains that center at interior mass with both rates equal to one half. At η=29/100 the mass m=1/2 and coordinates q=1/2, z=51/100 give x=0 and y=21/5000. A duplicated quadratic readout cannot realize this quartic displacement.")),
                Paragraph(Text("For leg ratio r=10 put d=2r/(1+r²)=20/101. The angular-clock targets have x=−d/4=−5/101 and y=−3d/(2(3+d²))=−3030/31003. At η=29/100 direct rates (0,1) force m=1/2 and violate the lower quartic bound. At m=7/12 the rates (0,100/107) match all three fractions. Substitution into the lower quartic slack gives −182681265455/177885766269792 at the direct rates and 58844341691875/153693302057100288 at the second pair. In the latter case the other three inequalities are strict as well. The application assumes the indicated three angular-clock weights and independent bit flips. The linked preparation gives the normalization and independent exact arithmetic at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7302372356."))),
            DescribeRole.Theorem))));
}
