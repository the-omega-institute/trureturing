using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class WideOctantLocalityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A middle voxel and a pair of holes give the exact nonlinear locality radius at any width.",
        H("Exact Octant Locality at Arbitrary Width"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("wide-octant-optimal-radius"),
                DeclarationHandle.Create(Prefix + "radius_iff"),
                H("Sharp radius for all positive block widths"),
                StatementSource.FromAuthor(RadiusCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a positive integer w, the carrier consists of the integer voxels "
                            + "in the cube with side length 2w. Each coordinate is in the lower "
                            + "or upper half, giving eight width-w blocks. The desired coarse "
                            + "output at a block is the OR of its own full-occupancy bit and "
                            + "those of its three face neighbors. A fine update is an arbitrary "
                            + "deterministic Boolean map. A voxel's output can depend on the "
                            + "input only within Manhattan radius r, a natural number. "
                            + "Exact realization holds on every fine state.")),
                    Paragraph(Text(
                        "For the base block let m be the integer part of w/2. At (m,m,m), "
                            + "a tangential coordinate of any relevant voxel differs by at "
                            + "most m. In the normal coordinate of a face neighbor the "
                            + "difference is at most 2w-1-m. In the target block itself the "
                            + "distance is at most 3m, which is at most 2w-1+m. The middle "
                            + "voxel sees all four blocks within 2w-1+m. Reflect each "
                            + "coordinate belonging to the upper half to transport the "
                            + "cover to any target octant.")),
                    Paragraph(Text(
                        "Choose one hole per contributing block, with holes (2w-1,0,0) and "
                            + "(0,2w-1,w-1) in the positive x and y neighbors of the base "
                            + "block. Their Manhattan distance is 5w-3. The criterion "
                            + "NonlinearOctantLocality.realizes_iff forces some output voxel "
                            + "to see both holes whenever "
                            + "a local realization exists. The triangle inequality gives "
                            + "twice r at least 5w-3. Its integer threshold is 2w-1+m.")),
                    Paragraph(Text(
                        "At widths one, two and four the least radii are one, four and nine. "
                            + "The result concerns arbitrary states on a single wall-free "
                            + "cube. Uniformly inflated seeds are a smaller domain in which "
                            + "a particular dilation can use a smaller radius."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("wide-octant-canonical-realizer"),
                DeclarationHandle.Create(Prefix + "canonical_rule"),
                H("A monotone realizing update at every allowed radius"),
                StatementSource.FromAuthor(CanonicalCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For voxel p, the canonical local rule R_r is the OR over the four "
                            + "relevant blocks of the AND of bits in the visible part of that "
                            + "block. Each full input block forces all relevant outputs true. "
                            + "If all outputs in a target block are true, at its middle voxel "
                            + "the visible part of each relevant block is the whole block. "
                            + "A positive local test there witnesses a full input block.")),
                    Paragraph(Text(
                        "For arbitrary positive w and every r at or above the sharp bound, "
                            + "the rule is local and monotone. Clamping the single coordinate "
                            + "that can cross into a face-neighbor shows each participating "
                            + "block meets the voxel's observation already by radius w. Thus "
                            + "the rule fixes the all-zero state as well as the all-one state. "
                            + "Each signed permutation preserves Manhattan distances and "
                            + "permutes the observed groups, so it commutes with the rule."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Threshold(Formula width) =>
        Seq(D(2), width, Sp, Minus, Sp, D(1), Sp, Plus, Sp,
            Apply("floor", new Formula.Fraction(width, D(2))));

    private static Formula RadiusCriterion()
    {
        Formula w = F.Id("w");
        Formula r = F.Id("r");
        Formula t = F.Id("T");
        return Disp(Seq(Open, Exists, Sp, t, Comma, Sp, Apply("Local", r, t),
            Sp, Land, Sp, Apply("Realizes", t), Close, Sp, Leftrightarrow, Sp,
            Threshold(w), Sp, Le, Sp, r));
    }

    private static Formula CanonicalCriterion()
    {
        Formula w = F.Id("w");
        Formula r = F.Id("r");
        Formula rule = new Formula.Subscript(F.Id("R"), r);
        return Disp(new Formula.Aligned([
            Seq(Threshold(w), Sp, Le, Sp, r, Sp, Rightarrow, Sp,
                Apply("Local", r, rule), Sp, Land, Sp, Apply("Realizes", rule), Sp, Land),
            Seq(Apply("Monotone", rule), Sp, Land, Sp, Apply("FixedUniform", rule),
                Sp, Land, Sp, Apply("Equivariant", rule)),
        ]));
    }
}
