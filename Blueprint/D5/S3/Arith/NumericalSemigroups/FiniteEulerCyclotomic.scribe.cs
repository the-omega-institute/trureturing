using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class FiniteEulerCyclotomicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite Euler ledger gives an actual cyclotomic product for an integral polynomial with nonzero evaluation at one.", H("Finite Euler support and cyclotomic factorization"), Blocks(
            Describe.Lean(DescribeId.Create("finiteeulercyclotomic-exists-cyclotomic-factorization-of-finite-euler-ledger"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.exists_cyclotomic_factorization_of_finite_euler_ledger"),
                H("exists_cyclotomic_factorization_of_finite_euler_ledger"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("When the ledger entry c_i vanishes for all i≥N, denominator clearing uses binomials X^(i+1)−1 with i<N. Each cyclotomic factor has index d dividing one of these i+1. Evaluation at one excludes index one, giving 1<d≤N. The represented constant coefficient fixes the unit."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finiteeulercyclotomic-iscyclotomic-of-finite-euler-ledger"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger"),
                H("isCyclotomic_of_finite_euler_ledger"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("Ciolan et al., Proposition 2.4, treats numerical-semigroup polynomials. The bounded factorization above gives the finite-support implication for any represented integral polynomial with nonzero evaluation at one. The constant coefficient supplied by the representation fixes the unit."))),
                DescribeRole.Theorem)), []));
}
