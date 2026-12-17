using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class NumericalSemigroupPolynomialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite gap formula gives the numerical semigroup polynomial and its Hilbert series.", H("The Hilbert series and polynomial of a numerical semigroup"), Blocks(
            Describe.Lean(DescribeId.Create("numericalsemigrouppolynomial-hilbert"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.hilbert"),
                H("hilbert"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The coefficient at n is one for a member of the additive submonoid and zero otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("numericalsemigrouppolynomial-semigrouppolynomial"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.semigroupPolynomial"),
                H("semigroupPolynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The finite gap formula is 1 + (X - 1) times the sum of X^n over the gaps below B."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("numericalsemigrouppolynomial-coe-semigrouppolynomial"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.coe_semigroupPolynomial"),
                H("coe_semigroupPolynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("When all n ≥ B belong to the submonoid, the finite gap formula equals (1 - X) times the Hilbert series in ℤ[[X]]."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("numericalsemigrouppolynomial-constantcoeff-semigrouppolynomial"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.constantCoeff_semigroupPolynomial"),
                H("constantCoeff_semigroupPolynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("For a cofinite additive submonoid and a conductor bound, the constant coefficient equals one because zero belongs to the submonoid."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("numericalsemigrouppolynomial-eval-one-semigrouppolynomial"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.eval_one_semigroupPolynomial"),
                H("eval_one_semigroupPolynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("Setting X = 1 in the finite gap formula gives one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("numericalsemigrouppolynomial-iscyclotomic"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial.IsCyclotomic"),
                H("IsCyclotomic"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("An integral polynomial is a finite product of cyclotomic polynomials of positive index with positive natural multiplicities. The empty product is allowed."))),
                DescribeRole.Definition)), []));
}
