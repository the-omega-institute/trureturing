using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings;

internal sealed class FixedPointAffineSpanDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/SetFamilies/ramani2026incidencerank");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coordinatewise affine maps with fixed points form a family of known size over any finite field. Their forward matrices have an exact span dimension and membership criterion, and two-factor composition has a distinct binary-field boundary.",
        H("Fixed points of coordinatewise affine maps"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-point-affine-property"),
                DeclarationHandle.Create(Owner + "hasFixedPoint"), H("Fixed-point family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An affine map belongs to the family when it fixes a single whole input. Each coordinate with multiplier one then has translation zero. Any multiplier other than one allows an arbitrary translation and determines a fixed coordinate."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fixed-point-affine-forward"),
                DeclarationHandle.Create(Owner + "forward"), H("Forward matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A column is indexed by an input. Its sole unit entry is in the row indexed by that input's output."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fixed-point-affine-span"),
                DeclarationHandle.Create(Owner + "fixedSpan"), H("Fixed-point matrix span"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the linear span of all forward matrices from the fixed-point family over the coefficient field."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fixed-point-affine-card"),
                DeclarationHandle.Create(Owner + "card_fixedPoint"), H("Family size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a field of order q and d axes, the count is (q(q−1)+1)^d. On each axis there are q intercepts for each multiplier other than one, and one identity map."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-point-affine-rank"),
                DeclarationHandle.Create(Owner + "finrank_fixedSpan"), H("Span dimension"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In a coefficient field where q is nonzero, the dimension is ((q−1)^2+2)^d. The one-axis basis takes all constant maps, the identity, and each line of the remaining slopes with nonzero intercept. The sums of complete slope classes agree, and an omitted line of a partial class supplies a reference for isolating coefficients by line sums.")),
                    Paragraph(Text("Ramani's affine-plane incidence rank lemma gives the corresponding one-axis rank over the reals. The Lean proof uses the slope-class basis over the stated coefficient field and takes its tensor product, with dimension one on the empty axis set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-point-affine-membership"),
                DeclarationHandle.Create(Owner + "mem_fixedSpan_iff"), H("Membership for individual maps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume q is nonzero in the coefficient field. For q greater than two, the forward matrix of a single map lies in the span exactly when the map has a fixed point. For q equal to two, all individual forward matrices lie in the span.")),
                    Paragraph(Text("On each axis, sum over the other output coordinates and evaluate along inputs with all coordinates equal. The linear displacement totals are equal across all nonzero displacements on the whole fixed-point span. A nonzero translation concentrates those totals on its own displacement. Over the binary field, the translation matrix is the sum of the constant-map matrices minus the identity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-point-affine-factors"),
                DeclarationHandle.Create(Owner + "factor_iff"), H("Two-factor composition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A map is a product of two members of the fixed-point family exactly when it belongs to the family or the field has more than two elements. A multiplier distinct from zero and one gives the factorization away from the binary field. On a binary axis the two available kinds of fixed-point map are constants and the identity, and composition stays in the family.")),
                    Paragraph(Text("The frozen act_comp law preserves a prescribed common fixed point under composition. Conversely, a map fixing c factors as itself and the identity, both fixing c. Evaluation at c plus the all-ones vector then identifies the map, since subtracting c gives its coordinate multipliers. Every multiplier vector occurs."))),
                DescribeRole.Theorem)),
        []));
}
