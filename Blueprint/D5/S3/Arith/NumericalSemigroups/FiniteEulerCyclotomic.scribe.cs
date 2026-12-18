using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class FiniteEulerCyclotomicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite Euler ledger gives an actual cyclotomic product for an integral polynomial with nonzero evaluation at one.", H("Finite Euler support and cyclotomic factorization"), Blocks(
            Describe.Lean(DescribeId.Create("finiteeulercyclotomic-iscyclotomic-of-finite-euler-ledger"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic.isCyclotomic_of_finite_euler_ledger"),
                H("isCyclotomic_of_finite_euler_ledger"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("The forward implication of Ciolan et al., Proposition 2.4, follows from a denominator-clearing identity over ℤ[X]. Each normalized irreducible factor divides some X^j-1, whose factors are the cyclotomic polynomials at positive divisors of j. Evaluation at one excludes Φ₁. The Euler representation at cutoff zero forces constant coefficient one, which fixes the unit. Counting equal indices gives positive multiplicities."))),
                DescribeRole.Theorem)), []));
}
