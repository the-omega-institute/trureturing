using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class NonlinearOctantLocalityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local Boolean realization of a disjunction of full groups and the sharp voxel radius on the cube.",
        H("Exact Nonlinear Octant Locality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("full-block-local-realization"),
                DeclarationHandle.Create(Prefix + "realizes_iff"),
                H("Criterion in terms of observed holes"),
                StatementSource.FromAuthor(RealizationCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let X be the input index type, P the output index type and I the "
                            + "group index type, with arbitrary cardinalities. B(i) and N(p) "
                            + "are subsets of X. The target tests whether any B(i) is entirely "
                            + "true. A realizing family assigns one Boolean output F(x,p) to "
                            + "each p. Locality means that equal values on N(p) give equal "
                            + "outputs at p. Realization means the conjunction of all outputs "
                            + "equals the target for every Boolean input x.")),
                    Paragraph(Text(
                        "Hole denotes the condition that every subset H of X meeting all B(i) "
                            + "has a common observation N(p) for which H intersect N(p) still "
                            + "meets all B(i). Groups are allowed to overlap or be empty, and "
                            + "empty index or output types are included.")),
                    Paragraph(Text(
                        "The least local output compatible with every positive state is true "
                            + "at p exactly when some B(i) has all of its observed inputs true. "
                            + "Any feasible local output must be true there, since the unobserved "
                            + "inputs can be completed to a full B(i). A negative input has a "
                            + "zero set meeting every B(i), and the hole condition provides an "
                            + "output at which all groups have an observed zero. Conversely, "
                            + "apply any realizing family to the input whose zeros are exactly "
                            + "H. An output must be false, which forces an observed zero in "
                            + "every group."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-minimum-voxel-radius"),
                DeclarationHandle.Create(Prefix + "radius_iff"),
                H("Minimum Manhattan radius four"),
                StatementSource.FromAuthor(RadiusCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The coordinate triples of a voxel are represented by octant bits j "
                            + "and internal bits u, with physical position 2j+u in the cube "
                            + "of side four. Each output octant requires the disjunction of "
                            + "its own and its three face-adjacent full-occupancy bits. Local "
                            + "requires each output voxel to depend only on voxels within "
                            + "nonnegative integer Manhattan radius r. Realizes requires the full-occupancy "
                            + "commuting equality on every one of the binary voxel arrays. "
                            + "The existential quantifier ranges over every deterministic "
                            + "Boolean update.")),
                    Paragraph(Text(
                        "For the lower octant, place one hole in each relevant source block. "
                            + "In the positive x and y adjacent blocks, choose respectively "
                            + "the holes (3,0,0) and (0,3,1). Their distance is seven, so a "
                            + "ball of radius at most three cannot contain both. The generic "
                            + "criterion rules out every such local realization. At radius "
                            + "four the inward corner (1,1,1) observes the entirety of all "
                            + "four relevant blocks. The other target octants have the same "
                            + "bound by reflections. This establishes the criterion for all "
                            + "inputs and every radius at least four."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-canonical-local-realizer"),
                DeclarationHandle.Create(Prefix + "canonical_rule"),
                H("Monotone symmetric realization at the optimum"),
                StatementSource.FromAuthor(CanonicalRule()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each output voxel p, test whether at least one of the four "
                            + "participating input blocks has all its voxels within the "
                            + "radius-r observation at p true. The rule R_r sets the bit of p "
                            + "to this test. The first theorem proves it realizes the "
                            + "full-occupancy coarse update. It is local and monotone since "
                            + "each observed group test is a conjunction of input bits.")),
                    Paragraph(Text(
                        "Every relevant block meets every radius-four output observation: "
                            + "clamp the coordinate of p to the participating input block in the single coordinate that may "
                            + "differ. Hence the all-zero input stays zero. The all-one input "
                            + "also stays one. Every signed axis permutation (including "
                            + "proper rotations) acts on both binary triples by the same "
                            + "signed permutation. It preserves Manhattan distance, the "
                            + "octant partition and face adjacency. Reindexing the relevant "
                            + "blocks and their observed voxels therefore commutes with "
                            + "the canonical rule."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula RealizationCriterion()
    {
        Formula b = F.Id("B");
        Formula n = F.Id("N");
        Formula f = F.Id("F");
        return Disp(Seq(Open, Exists, Sp, f, Comma, Sp, Apply("Local", n, f),
            Sp, Land, Sp, Apply("Realizes", b, f), Close, Sp, Leftrightarrow, Sp,
            Apply("Hole", b, n)));
    }

    private static Formula RadiusCriterion()
    {
        Formula r = F.Id("r");
        Formula t = F.Id("T");
        return Disp(Seq(Open, Exists, Sp, t, Comma, Sp, Apply("Local", r, t),
            Sp, Land, Sp, Apply("Realizes", t), Close, Sp, Leftrightarrow, Sp,
            D(4), Sp, Le, Sp, r));
    }

    private static Formula CanonicalRule()
    {
        Formula r = F.Id("r");
        Formula rule = new Formula.Subscript(F.Id("R"), r);
        return Disp(new Formula.Aligned([
            Seq(D(4), Sp, Le, Sp, r, Sp, Rightarrow, Sp, Apply("Local", r, rule),
                Sp, Land, Sp, Apply("Realizes", rule), Sp, Land),
            Seq(Apply("Monotone", rule), Sp, Land, Sp, Apply("FixedUniform", rule),
                Sp, Land, Sp, Apply("Equivariant", rule)),
        ]));
    }
}
