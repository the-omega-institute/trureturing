using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Matching;

internal sealed class ProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A diagonal projection for tripartite matchings", H("A diagonal projection for tripartite matchings"),
        Blocks(
            Paragraph(Text("A variable survives the substitution exactly when the third coordinate agrees with the first. All coefficients and polynomial identities in the substitution work over every commutative semiring.")),
            Describe.Lean(DescribeId.Create("project-matching-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching_over"),
                H("project_matching_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Summands with nonidentity third permutation acquire a zero factor. The remaining sum is the permanent over the original commutative semiring.")))),
            Describe.Lean(DescribeId.Create("permanent-lower-bound-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.permanent_lower_bound_over"),
                H("permanent_lower_bound_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Fix the threshold at a characteristic different from two before choosing the coefficient field. The exponent coefficient is 1/1600².")))),
            Describe.Lean(DescribeId.Create("rationalpermanentfixed"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanentFixed"),
                H("rationalPermanentFixed"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("In characteristic zero the bound at 1/1600² applies to the rational permanent.")))),
            Describe.Lean(DescribeId.Create("rationalpermanent"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.rationalPermanent"),
                H("rationalPermanent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The explicit coefficient witnesses an absolute positive real constant for the rational permanent bound.")))),
            Describe.Lean(DescribeId.Create("matching-lower-bound-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound_over"),
                H("matching_lower_bound_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The diagonal substitution preserves the gate budget and transfers the permanent inequality to tripartite matchings over every field outside characteristic two.")))),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.computes_project"),
                H("computes_project"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Replace each circuit input leaf by its chosen input or scalar. Addition and multiplication preserve the original dependency order.")))),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.project_matching"),
                H("project_matching"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Only the identity permutation survives in the third coordinate. Summing the remaining permutations gives the permanent.")))),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Projection.matching_lower_bound"),
                H("matching_lower_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Apply size preservation to project a matching circuit onto the permanent.")))))));
}
