using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class ExtensiveOctantLocalityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/ExtensiveOctantLocality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Preserving occupied voxels fixes the location of a single-hole obstruction.",
        H("Sharp Octant Locality with Extensivity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("extensive-octant-optimal-radius"),
                DeclarationHandle.Create(Prefix + "extensive_radius_iff"),
                H("Sharp extensive realization radius at every positive width"),
                StatementSource.FromAuthor(RadiusCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each positive integer block width w and natural radius r, use the eight "
                            + "width-w blocks of the wall-free 2w-sided voxel cube. Full occupancy is "
                            + "the coarse readout. The coarse rule takes the OR of the target block "
                            + "and its three face neighbors. Realization holds on every binary input. "
                            + "Extensivity requires a lit input voxel to remain lit.")),
                    Paragraph(Text(
                        "Place a unique hole in every block, with p=(0,0,0) in the lower "
                            + "block and q=(2w-1,w-1,w-1) in its positive first-axis neighbor. "
                            + "The lower output must be nonfull, and extensivity forces its "
                            + "only possible hole to be p. Filling q forces the lower "
                            + "output to be full. The two inputs differ only at q and the "
                            + "outputs differ at p, so the sensing radius must cover their "
                            + "Manhattan distance 4w-3.")),
                    Paragraph(Text(
                        "At radius 4w-3, every target voxel sees its entire block and all "
                            + "three face neighbors. The three coordinate differences are "
                            + "bounded by w-1 apiece within a block. At most one of those "
                            + "bounds increases to 2w-1 between face neighbors. This gives "
                            + "radii five and thirteen at widths two and four."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("extensive-octant-canonical-realizer"),
                DeclarationHandle.Create(Prefix + "canonical_extensive"),
                H("An extensive, monotone and equivariant realizing rule"),
                StatementSource.FromAuthor(CanonicalCriterion()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For positive w and any r at or above the sharp bound, take the "
                            + "pointwise OR of the input voxel and the canonical local rule "
                            + "from WideOctantLocality.canonical_rule. The local rule tests "
                            + "whole source blocks at these radii. If a contributing block "
                            + "is full, all outputs in the target are lit. Otherwise any "
                            + "target input hole remains a hole. The new rule is local "
                            + "and extensive, is monotone, fixes the two uniform states "
                            + "and commutes with every signed axis permutation. It is pointwise least among all extensive exact realizing updates: such an update must retain a lit input voxel, and it must light every target voxel whenever the coarse output is true.")),
                    Paragraph(Text(
                        "This result constrains arbitrary-state extensive rules on the "
                            + "bounded eight-block cube. A fixed nearest-neighbor dilation "
                            + "or a multi-step schedule has its own realization conditions."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Threshold(Formula width) =>
        Seq(D(4), width, Sp, Minus, Sp, D(3));

    private static Formula RadiusCriterion()
    {
        Formula w = F.Id("w");
        Formula r = F.Id("r");
        Formula t = F.Id("T");
        return Disp(Seq(Open, Exists, Sp, t, Comma, Sp, Apply("Local", r, t),
            Sp, Land, Sp, Apply("Realizes", t), Sp, Land, Sp, Apply("Extensive", t),
            Close, Sp, Leftrightarrow, Sp, Threshold(w), Sp, Le, Sp, r));
    }

    private static Formula CanonicalCriterion()
    {
        Formula w = F.Id("w");
        Formula r = F.Id("r");
        Formula rule = new Formula.Subscript(F.Id("E"), r);
        return Disp(new Formula.Aligned([
            Seq(Threshold(w), Sp, Le, Sp, r, Sp, Rightarrow, Sp,
                Apply("Local", r, rule), Sp, Land, Sp, Apply("Realizes", rule), Sp, Land),
            Seq(Apply("Extensive", rule), Sp, Land, Sp, Apply("Monotone", rule), Sp, Land,
                Sp, Apply("FixedUniform", rule), Sp, Land, Sp, Apply("Equivariant", rule), Sp, Land,
                Sp, Apply("LeastExtensiveRealizer", rule)),
        ]));
    }
}
