using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class ZeroAngleCuspAnnulusDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Horoballs =
        LibraryNoteRef.Create("D5/L/Convexity/prosanov2020idealpolyhedral");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ideal octahedron has an exact local cusp return and sharp adjacent horoball cutoff.",
        H("Cusp geometry of the ideal octahedron"),
        Blocks(
            Paragraph(Text("The starting coordinate calculation is due to Wenlin Zhang in pull request #43127. Use Lorentz coordinates (t,x,y,z) with height q=t−x and screen coordinates U=y+z and V=y−z.")),
            Describe.Lean(DescribeId.Create("zero-octahedron-section"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.section_square"),
                H("The face inequalities cut out a square below height one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the Lorentz unit sheet, assume 0<q<1. The four face inequalities at the ray (1,1,0,0) and the four strict opposite-face inequalities hold exactly when |U| and |V| are at most q. The coordinate width in either direction is 2q. Do, Hui and Purcell give the geometric square cross-section in the proof of Lemma 5.5, https://doi.org/10.2140/pjm.2025.339.167."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-octahedron-cusp-return"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.cusp_return"),
                H("Alternating side reflections give a positive unfolded translation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n>0 pairs at height q>0, apply the negative-face reflection first in each pair. The return preserves q and V and shifts U by 4nq. The return also fixes the null vector (1,1,0,0) itself. The ratio of displacement to coordinate width 2q is 2n. A quotient-annulus interpretation requires the separate geometric gluing of the strips."))),
                DescribeRole.Theorem),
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
            Describe.Lean(DescribeId.Create("zero-octahedron-antipodal-packing"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.antipodal_disjoint"),
                H("The two antipodal open horoballs are disjoint below unit cutoffs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Horoballs),
                Blocks(Paragraph(Text("The antipodal levels are t−x and t+x. If both cutoffs are at most one and t−x>0, no unit point lies strictly below both. Their product at a unit point is 1+y²+z²."))),
                DescribeRole.Theorem),
            Paragraph(Text("The attachment to the finite edge-star carrier, the metric quotient and positive-angle gluing remain separate geometric obligations.")))));
}
