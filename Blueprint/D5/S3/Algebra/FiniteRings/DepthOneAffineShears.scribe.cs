using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings;

internal sealed class DepthOneAffineShearsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/FiniteRings/DepthOneAffineShears.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A depth-one family of coordinate shears has independent affine coefficients on its prescribed edges, diagonal and translations.",
        H("Normal form for depth-one affine shears"),
        Blocks(
            Describe.Lean(DescribeId.Create("affine-shear-evaluation"),
                DeclarationHandle.Create(Owner + "evaluate"), H("Affine coefficient evaluation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Split the coordinates over a field into source and target blocks. Each target has a finite set of allowed source coordinates. At each coordinate the evaluation uses its own slope and shift. At each target it also adds the specified multiples of the allowed source coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-shear-generators"),
                DeclarationHandle.Create(Owner + "generated"), H("The generated transformation monoid"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Allow every coordinatewise affine map, including zero slopes. For each prescribed edge, also allow the map that adds the source coordinate to the target and preserves all other coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-shear-normal-form"),
                DeclarationHandle.Create(Owner + "normal_form"), H("Unique coefficients and exact generation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Zero and the individual coordinate basis vectors determine every coefficient. If the total edge set is finite, the maps with these coefficients are exactly the generated transformations.")),
                    Paragraph(Text("An infinite star shows why finite incoming sets alone cannot give unrestricted generation. With one source and infinitely many targets, any finite product of generators makes only finitely many targets depend on the source. The normal form with coefficient one on every edge is therefore outside the generated monoid.")),
                    Paragraph(Text("For a nonzero coefficient, scale its source before the unit shear and undo the source scaling afterwards. For a zero coefficient, use the identity. Each shear preserves every source coordinate, so the weighted shears add their contributions independently. Apply the target slopes before the shears, and then apply the source slopes and all translations. This works for arbitrary slopes on both blocks, including zero.")),
                    Paragraph(Text("In a composite, the new coefficient on an edge is the sum of its two original coefficients scaled by the appropriate target and source slopes. The source shifts entering the second map contribute to the new target shifts. This keeps the composite in the stated normal form."))),
                DescribeRole.Theorem)),
        []));
}
