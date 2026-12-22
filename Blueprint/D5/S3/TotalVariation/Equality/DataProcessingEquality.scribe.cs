using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation.Equality;

internal sealed class DataProcessingEqualityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Total-variation channel contraction is exact precisely when each output column avoids mixing the two strict sign supports of the input discrepancy.",
        H("Equality in Total-Variation Data Processing"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("total-variation-channel-equality-is-no-sign-mixing"),
                DeclarationHandle.Create(
                    "D5/S3/TotalVariation/Equality/DataProcessingEquality.total_variation_channel_eq_iff_no_sign_mixing"),
                H("Channel equality is absence of sign mixing"),
                StatementSource.FromAuthor(Disp(Seq(
                    Begin, Grp(F.Id("gathered")),
                    Forall, Sp, F.Id("X"), Comma, Sp, F.Id("Y"), Esc,
                    OpenBracket,
                    Operatorname, Grp(F.Id("Fintype")), Open, F.Id("X"), Close,
                    CloseBracket, Sp,
                    OpenBracket,
                    Operatorname, Grp(F.Id("Fintype")), Open, F.Id("Y"), Close,
                    CloseBracket, Comma, RowBreak,
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("q"), Colon, Sp,
                    F.Id("X"), To, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp,
                    F.Id("W"), Colon, Sp,
                    F.Id("X"), To, Sp, F.Id("Y"), To, Sp, Mathbb, Grp(F.Id("R")), Comma, RowBreak,
                    Open,
                    Open, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Comma, Sp,
                    D(0), Le, Sp, F.Id("W"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
                    Close, Sp, Land, Sp,
                    Open, Forall, Sp, F.Id("x"), Comma, Sp,
                    Sum, Underscore, Grp(F.Id("y")), Sp,
                    F.Id("W"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
                    Eq, Sp, D(1), Close, Close,
                    Sp, Rightarrow, Sp, RowBreak,
                    Operatorname, Grp(F.Id("TV")), Open,
                    Operatorname, Grp(F.Id("channelOutput")), Open,
                    F.Id("W"), Comma, Sp, F.Id("p"), Close, Comma, Sp,
                    Operatorname, Grp(F.Id("channelOutput")), Open,
                    F.Id("W"), Comma, Sp, F.Id("q"), Close, Close,
                    Eq, Sp,
                    Operatorname, Grp(F.Id("TV")), Open,
                    F.Id("p"), Comma, Sp, F.Id("q"), Close,
                    Sp, Leftrightarrow, Sp, RowBreak,
                    Forall, Sp, F.Id("y"), Comma, Sp,
                    Open,
                    Open, Forall, Sp, F.Id("x"), Comma, Sp,
                    F.Id("p"), Open, F.Id("x"), Close, Lt, Sp,
                    F.Id("q"), Open, F.Id("x"), Close, Sp, Rightarrow, Sp,
                    F.Id("W"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
                    Eq, Sp, D(0), Close,
                    Sp, Lor, Sp, RowBreak,
                    Open, Forall, Sp, F.Id("x"), Comma, Sp,
                    F.Id("q"), Open, F.Id("x"), Close, Lt, Sp,
                    F.Id("p"), Open, F.Id("x"), Close, Sp, Rightarrow, Sp,
                    F.Id("W"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
                    Eq, Sp, D(0), Close,
                    Close, Dot,
                    End, Grp(F.Id("gathered"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let p and q be arbitrary real functions on a finite input carrier, and " +
                        "let W be a nonnegative row-stochastic channel. The channel preserves " +
                        "their total variation exactly when every output y kills all inputs from " +
                        "one of the two strict sign supports of p - q.")),
                    Paragraph(Text(
                        "The strict inequalities are essential at the boundary. Inputs with " +
                        "p(x) = q(x) impose no condition, and a zero channel weight contributes " +
                        "to neither sign. Thus a column may meet both strict supports as sets, " +
                        "but it cannot give positive weight to both; an identically zero output " +
                        "column satisfies both alternatives.")),
                    Paragraph(Text(
                        "The contraction proof is a sum of one triangle inequality for each " +
                        "output column. Row normalization preserves the total absolute input " +
                        "mass across all columns, so global equality holds exactly when every " +
                        "columnwise triangle inequality is an equality. A private finite signed-" +
                        "mass lemma identifies that equality with sign coherence, and channel " +
                        "nonnegativity converts coherence into the displayed support condition.")),
                    Paragraph(Text(
                        "No normalization, nonnegativity, or equal-mass assumption is placed on " +
                        "p and q. The result classifies equality for the fixed triple (p, q, W); " +
                        "it does not classify channels that preserve total variation for every " +
                        "input pair, and it states no measure-theoretic analogue.")),
                    Paragraph(Text(
                        "For a stress-labelled Ramsey record, let each bin carry nonnegative even and odd parity masses a and b, " +
                        "with total mass one over all bins. For a visibility z between minus one and one, " +
                        "the two binary outputs in a bin have probabilities ((a + b) plus or minus " +
                        "z(a − b))/2. If the record also reads parity, swap the two odd outputs to align " +
                        "the contrast signs. The corresponding contrast magnitude in each parity is then " +
                        "its mass.")),
                    Paragraph(Text(
                        "For visibilities z and z′ in the same interval, the parity-resolved variation is " +
                        "|z − z′|/2. Forgetting parity in the original binary labels gives variation " +
                        "equal to |z − z′|/2 times the sum of |a − b| across bins. Since |a − b| equals " +
                        "a + b − 2 min(a,b), the factor is one minus twice the summed overlap. " +
                        "Discarding the bin gives the absolute value of the summed magnetization in place " +
                        "of the sum of absolute magnetizations, an instance of total_variation_channel_le.")),
                    Paragraph(Text(
                        "For distinct visibilities, the even and odd contributions to the same bin " +
                        "and original output sign have opposite strict signs whenever both parity masses " +
                        "are positive. The no-sign-mixing criterion therefore gives equality between the " +
                        "parity-resolved and bin-resolved variations exactly when each bin has a zero " +
                        "parity mass. Equal visibilities make both variations zero."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Ramsey variation for arbitrary real visibilities"), Blocks(
                Paragraph(Text(
                    "On a finite carrier J, take nonnegative even and odd masses aⱼ and bⱼ with " +
                    "Σⱼ(aⱼ + bⱼ) = 1. Write wⱼ = aⱼ + bⱼ, qⱼ = aⱼ − bⱼ, " +
                    "s = Σⱼ min(aⱼ,bⱼ), and d = |z − z′|/2. For arbitrary real z and z′, use " +
                    "plus(w,q,z) = (w + zq)/2 and minus(w,q,z) = (w − zq)/2. The two entries " +
                    "sum to w in each bin. In the physical range z,z′ ∈ [−1,1], the bound |qⱼ| ≤ wⱼ " +
                    "makes both entries nonnegative at either setting, and summing their bin weights " +
                    "gives probability normalization.")),
                Paragraph(Text(
                    "Subtract the entries at the two settings to get (z − z′)q/2 and −(z − z′)q/2. " +
                    "Their half-sum of absolute values is binVariation(w,q,z,z′) = d|q|. " +
                    "The unlabelled pair has weight 1 and contrast Σⱼ qⱼ, so its variation is " +
                    "d|Σⱼ qⱼ|. The labelled record sums the bin variations to d Σⱼ |qⱼ|. " +
                    "The parity-corrected record uses wⱼ as the contrast in each bin after swapping " +
                    "the odd outputs, so its variation is d Σⱼ |wⱼ| = d by nonnegativity and normalization.")),
                Paragraph(Text(
                    "If aⱼ ≤ bⱼ, then |qⱼ| = bⱼ − aⱼ = wⱼ − 2aⱼ. If bⱼ ≤ aⱼ, then " +
                    "|qⱼ| = aⱼ − bⱼ = wⱼ − 2bⱼ. Thus Σⱼ |qⱼ| = 1 − 2s, and the labelled " +
                    "variation is d(1 − 2s). The finite-sum triangle inequality gives " +
                    "|Σⱼ qⱼ| ≤ Σⱼ |qⱼ|. Since d ≥ 0 and s ≥ 0, " +
                    "unlabelled ≤ labelled ≤ corrected.")),
                Paragraph(Text(
                    "When d = 0, equivalently z = z′, the labelled and corrected variations are both zero. " +
                    "When d > 0, cancelling d in d(1 − 2s) = d gives equality exactly when s = 0. " +
                    "Each minimum is nonnegative, so the sum vanishes exactly when every minimum is zero. " +
                    "For nonnegative masses this is equivalent to aⱼ = 0 or bⱼ = 0 in every bin.")),
                Paragraph(Text(
                    "ElonSG credits §39.13 of The Geometry of Quantum Computation as the " +
                    "motivation for this finite pointer model. The specialized theorem and its Reg " +
                    "registration are cited as historical source evidence. " +
                    "[Original source commit](https://github.com/the-omega-institute/trureturing/commit/a8d636ef06c1828fb4ac2f63ee3bb78a89cbc332) · " +
                    "[Original Lean](https://github.com/the-omega-institute/trureturing/blob/a8d636ef06c1828fb4ac2f63ee3bb78a89cbc332/D5/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey.lean) · " +
                    "[Original Reg](https://github.com/the-omega-institute/trureturing/blob/a8d636ef06c1828fb4ac2f63ee3bb78a89cbc332/Reg/D5/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey.lean) · " +
                    "[Book §39.13](https://github.com/the-omega-institute/trureturing-books/blob/a33b756fbfea0038c3cd5ea5f2471c4a0f02d23e/books/quantum-geometry/en/ch39-s43-world-operator-complementarity-and-quantum-gravity-closure.md#L1)")),
                Paragraph(Text(
                    "The original Reg law uses a dependent family with parameter (J, Fintype J) " +
                    "and states consisting of pairs of mass functions on J. Under the same nonnegativity " +
                    "and unit-mass hypotheses, it asserts all the formulas and comparisons above for all " +
                    "real z,z′, using the family's readout for s in the labelled formula. The actual " +
                    "readout is Σⱼ min(aⱼ,bⱼ). The erasure replaces that readout with zero throughout " +
                    "the family while the masses and binary entries in the law stay fixed.")),
                Paragraph(Text(
                    "On Unit with a = b = 1/2 and z = 1, z′ = 0, the actual readout is 1/2 and the " +
                    "labelled variation is zero since q = 0. The erased law demands 1/2, so the " +
                    "intervention fails. On the same Unit carrier the pure state a = 1, b = 0 gives " +
                    "readout zero, showing dependence on the mass state at fixed carrier. The original " +
                    "source registration records continuation as `.unknown`. The machine-checked " +
                    "theorem on this page is the general channel equality above.")),
                Paragraph(Text(
                    "A historical report covers a separate six-dimensional qubit–pointer matrix replay. " +
                    "It reports exact rational Born probabilities for three visibilities and three rotation " +
                    "angles, with identical kinetic marginals. At (cos θ, sin θ) = (3/5, 4/5) and " +
                    "z = 1, z′ = 0, the unlabelled, labelled and corrected variations are 9/50, 8/25 " +
                    "and 1/2 respectively. At full transfer the same comparison gives 0, 1/2 and 1/2. " +
                    "The calculation uses pointer kinetic energy as a parity-even stress component. " +
                    "Connecting it to a spacetime measurement requires a gravitational model. " +
                    "[Matrix replay report](https://github.com/the-omega-institute/trureturing-experiments/blob/46187e46f285bb6701515786aef66721f5afab7d/experiments/quantum-geometry/compact-ward-density/stress-labelled-ramsey.md) · " +
                    "[Matrix replay Python source](https://github.com/the-omega-institute/trureturing-experiments/blob/46187e46f285bb6701515786aef66721f5afab7d/experiments/quantum-geometry/compact-ward-density/ch39-stress-labelled-ramsey.py)")))))));
}
