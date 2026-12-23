using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class ExtensiveObservationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact required observations for extensive local realization with full-block readout.",
        H("Observation Support of Extensive Block Descent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("extensive-observation-exact-support"),
                DeclarationHandle.Create(Prefix + "realizes_iff"),
                H("Necessary and sufficient observation support"),
                StatementSource.FromAuthor(SupportCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X and I be arbitrary types, b a map from X to I, J a "
                            + "participating-block relation on I, and N(p) a set of "
                            + "observed voxels for each p in X. A block indexed by i "
                            + "is the fiber of b over i and is full when every voxel "
                            + "in it is lit. An empty block is full by vacuity. The "
                            + "desired coarse output at i is true when at least one "
                            + "participating block is full. Locality requires equal "
                            + "input restrictions to N(p) to give equal output at p. "
                            + "Extensivity requires preserving every lit input voxel.")),
                    Paragraph(Text(
                        "The condition Support holds when for each target index i, "
                            + "some participating block is empty, or i itself participates "
                            + "and every p in its block observes p and all voxels in "
                            + "every other participating block. The first alternative "
                            + "makes the desired coarse output constant one. In its "
                            + "absence, a state lit only in the target block forces that "
                            + "block to participate. This argument also handles an "
                            + "empty target block.")),
                    Paragraph(Text(
                        "For a target without an empty participant, force observation of a voxel q in another participating "
                            + "block, make p the sole hole of the target block and q "
                            + "the sole hole of q's block, keeping all other blocks "
                            + "unlit. Extensivity leaves p as the only possible output "
                            + "hole, while filling q forces the target output full. "
                            + "The two inputs differ only at q, which therefore belongs "
                            + "to N(p). Taking q=p with the target itself as participating "
                            + "block proves observation of p. No finiteness or surjectivity "
                            + "hypothesis is required."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("extensive-observation-least-rule"),
                DeclarationHandle.Create(Prefix + "canonical_rule"),
                H("A monotone least extensive realizing rule"),
                StatementSource.FromAuthor(CanonicalCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The rule ORs the presence of an empty participating block, "
                            + "the queried input voxel, and full occupancy of another "
                            + "participating block. Under Support this rule is local, "
                            + "since the first case is constant and the remaining "
                            + "tests use only the prescribed observations. Full "
                            + "coarse output forces each target voxel lit. Under Support, a negative "
                            + "coarse output has a target input hole, which the rule "
                            + "preserves. A comparison rule dominates this rule pointwise exactly when "
                            + "it is extensive and fills every coarse-positive target. "
                            + "The rule is monotone independently of Support.")),
                    Paragraph(Text(
                        "Locality is equivalent to ObservationSupport. At a target without "
                            + "an empty participant, every queried voxel must observe itself "
                            + "and all voxels of each other participating block. Exact "
                            + "realization is equivalent to AdmissibleParticipation. Each "
                            + "target must have an empty participant or participate in its "
                            + "own update. These are independent tests of the canonical rule.")),
                    Paragraph(Text(
                        "Every monotone extensive exact realizing map equals the canonical "
                            + "rule. At a coarse-negative target, filling all its original "
                            + "holes except p keeps its coarse bit negative. Extensivity and "
                            + "exactness then force p to stay unlit, and monotonicity forces "
                            + "the same for the original input. This applies to comparison "
                            + "maps regardless of their observation sets.")),
                    Paragraph(Text(
                        "When all blocks are nonempty and each block participates "
                            + "in its own output, each voxel must observe itself "
                            + "and every voxel of each other participating block. "
                            + "The rule has no need to read the remaining voxels of "
                            + "its own block. This result specifies observation support "
                            + "for arbitrary sets of voxels. It does not identify a "
                            + "finite computation for infinite observation sets."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula SupportCriterion()
    {
        Formula b = F.Id("b");
        Formula j = F.Id("J");
        Formula n = F.Id("N");
        Formula t = F.Id("T");
        return Disp(new Formula.Aligned([
            Seq(Open, Open, Exists, Sp, t, Comma, Sp, Apply("Local", n, t), Sp, Land, Sp,
                Apply("Realizes", b, j, t), Sp, Land, Sp, Apply("Extensive", t), Close,
                Sp, Leftrightarrow, Sp, Apply("Support", b, j, n), Close, Sp, Land),
            Seq(Open, Apply("UniqueMonotoneExtensiveLocalRealizer", b, j, n), Sp, Leftrightarrow, Sp,
                Apply("Support", b, j, n), Close),
        ]));
    }

    private static Formula CanonicalCriterion()
    {
        Formula b = F.Id("b");
        Formula j = F.Id("J");
        Formula n = F.Id("N");
        Formula rule = new Formula.Subscript(F.Id("R"), Seq(b, Comma, j));
        return Disp(new Formula.Aligned([
            Seq(Open, Apply("Local", n, rule), Sp, Leftrightarrow, Sp,
                Apply("ObservationSupport", b, j, n), Close, Sp, Land),
            Seq(Open, Apply("Realizes", b, j, rule), Sp, Leftrightarrow, Sp,
                Apply("AdmissibleParticipation", b, j), Close, Sp, Land),
            Seq(Apply("Extensive", rule), Sp, Land, Sp, Apply("Monotone", rule), Sp, Land,
                Sp, Apply("DominanceCriterion", b, j, rule), Sp, Land),
            Seq(Apply("UniqueMonotoneExtensiveRealizer", b, j, rule)),
        ]));
    }
}
