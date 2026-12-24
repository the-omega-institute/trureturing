using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class ExtensiveObservationUniquenessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separate the canonical rule's two exact conditions and identify every monotone extensive realizer.",
        H("Observation, Participation, and Uniqueness of Extensive Descent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("extensive-observation-independent-criteria"),
                DeclarationHandle.Create(Prefix + "canonical_conditions"),
                H("Independent necessary and sufficient conditions"),
                StatementSource.FromAuthor(Criteria()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use arbitrary block map b, participating relation J and observation family N "
                            + "as in ExtensiveObservation. The canonical rule is local exactly "
                            + "when ObservationSupport holds: at a site whose target has no empty "
                            + "participating block, observe the site itself and every site in every "
                            + "other participating block. No observation is needed at a target with "
                            + "an empty participating block, whose output is constantly true.")),
                    Paragraph(Text(
                        "Necessity follows from pairs changing a single bit. When no participating "
                            + "block is empty, lighting only the queried site forces its canonical "
                            + "output to change from false to true. For a site q in another participating "
                            + "block, light that entire block except q, then fill q. The canonical "
                            + "target-site bit changes even when exact coarse realization is impossible. "
                            + "Sufficiency follows from agreement on the prescribed observations.")),
                    Paragraph(Text(
                        "Exact commutation is equivalent to AdmissibleParticipation, meaning that every "
                            + "target has an empty participating block or participates in its own update. "
                            + "With universal observation sets locality always holds, so the earlier "
                            + "joint criterion gives this exact commutation condition. For a nonempty "
                            + "target without any participant, for example, the canonical rule is the "
                            + "identity, which is local for self-observation but does not realize the "
                            + "constantly false coarse output."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("extensive-observation-unique-monotone-realizer"),
                DeclarationHandle.Create(Prefix + "unique_realizer"),
                H("Uniqueness of monotone extensive exact realization"),
                StatementSource.FromAuthor(Uniqueness()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The canonical rule is the pointwise least among extensive maps satisfying the "
                            + "positive coarse implication. For an arbitrary monotone extensive exact "
                            + "commutor, consider an input for which the canonical bit at p is false. "
                            + "Its input bit is false and the target's coarse bit is false. Fill all "
                            + "other sites of the target block. Its original hole at p keeps the target "
                            + "nonfull, and no other block changes. The exact commutor must leave p unlit, "
                            + "since extensivity preserves the other lit target sites. Monotonicity forces "
                            + "p to be unlit on the original input as well.")),
                    Paragraph(Text(
                        "This proves equality of every monotone extensive exact commutor with the "
                            + "canonical update, with no locality assumption on the comparison map. "
                            + "Consequently the original Support criterion is equivalent to unique "
                            + "existence of a local monotone extensive exact realizing rule. The "
                            + "statement remains valid for arbitrary site and block types."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Criteria()
    {
        Formula b = F.Id("b");
        Formula j = F.Id("J");
        Formula n = F.Id("N");
        Formula rule = new Formula.Subscript(F.Id("R"), Seq(b, Comma, j));
        return Disp(new Formula.Aligned([
            Seq(Open, Apply("Local", n, rule), Sp, Leftrightarrow, Sp,
                Apply("ObservationSupport", b, j, n), Close, Sp, Land),
            Seq(Open, Apply("Realizes", b, j, rule), Sp, Leftrightarrow, Sp,
                Apply("AdmissibleParticipation", b, j), Close),
        ]));
    }

    private static Formula Uniqueness()
    {
        Formula b = F.Id("b");
        Formula j = F.Id("J");
        Formula n = F.Id("N");
        Formula rule = new Formula.Subscript(F.Id("R"), Seq(b, Comma, j));
        Formula t = F.Id("T");
        return Disp(new Formula.Aligned([
            Seq(Open, Forall, Sp, t, Comma, Sp, Apply("Realizes", b, j, t),
                Sp, Land, Sp, Apply("Extensive", t), Sp, Land, Sp, Apply("Monotone", t),
                Sp, Rightarrow, Sp, t, Sp, Eq, Sp, rule, Close, Sp, Land),
            Seq(Open, Apply("UniqueMonotoneExtensiveLocalRealizer", b, j, n), Sp,
                Leftrightarrow, Sp, Apply("Support", b, j, n), Close),
        ]));
    }
}
