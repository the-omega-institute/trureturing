using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class ZeroAngleCuspAnnulusDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Horoballs =
        LibraryNoteRef.Create("D5/L/Convexity/prosanov2020idealpolyhedral");

    private static readonly LibraryNoteRef OctahedralSection =
        LibraryNoteRef.Create("D5/L/Convexity/dohuipurcell2025rodvolume");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ideal octahedron has an exact local cusp return and sharp adjacent horoball cutoff.",
        H("Cusp geometry of the ideal octahedron"),
        Blocks(
            Paragraph(Text("The starting coordinate calculation is due to Wenlin Zhang in pull request #43127. Use Lorentz coordinates (t,x,y,z) with height q=t−x and screen coordinates U=y+z and V=y−z.")),
            Describe.Lean(DescribeId.Create("zero-octahedron-section"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.section_square"),
                H("The face inequalities cut out a square below height one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(OctahedralSection),
                Blocks(Paragraph(Text("On the Lorentz unit sheet, assume 0<q<1. The four face inequalities at the ray (1,1,0,0) and the four strict opposite-face inequalities hold exactly when |U| and |V| are at most q. The coordinate width in either direction is 2q."))),
                DescribeRole.Theorem),
            Paragraph(Text("The frozen ConicalCuspFirstJet screen and axial formulas at parameter one give the unfolded return. Apply the negative-face reflection first in each of n pairs. The return preserves q and V and adds 4nq to U. Each face normal pairs to zero with the null vector (1,1,0,0), so each reflection fixes the vector itself. On the unit sheet at 0<q<1, the ratio of displacement to coordinate width is 2n.")),
            Describe.Lean(DescribeId.Create("zero-octahedron-adjacent-packing"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_horoballs_overlap_iff"),
                H("Adjacent open horoballs meet exactly above the product cutoff"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Horoballs),
                Blocks(Paragraph(Text("On the future unit sheet take positive cutoffs A and B on t−x and t−y. There is a point strictly below both cutoffs exactly when 2AB>1. The forward direction uses the identity 2(t−x)(t−y)−1=(t−x−y)²+z². For the reverse direction take a between 1/(2B) and A, then set b=1/(2a) and use the point (a+b,b,a,0)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-octahedron-adjacent-contact"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_contact"),
                H("The cutoff boundary has one explicit contact point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Horoballs),
                Blocks(Paragraph(Text("If A,B>0 and 2AB=1, the future unit point (A+B,B,A,0) is the unique common point of the bounding horospheres. The squared terms in the product identity both vanish there, placing it on the edge between the two rays."))),
                DescribeRole.Theorem),
            Paragraph(Text("The antipodal levels are t−x and t+x. Their product on the unit sheet is 1+y²+z². If t−x>0 and each level is strictly below a cutoff at most one, their product is strictly below one, which is impossible.")),
            Paragraph(Text("The attachment to the finite edge-star carrier, the metric quotient and positive-angle gluing remain separate geometric obligations.")))));
}
