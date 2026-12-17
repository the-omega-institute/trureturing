using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class IntegralEulerFactorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integral Euler factors respect addition of exponents and power substitution.", H("Algebra of integral Euler factors"), Blocks(
            Describe.Lean(DescribeId.Create("integraleulerfactors-factor-add"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_add"),
                H("factor_add"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("At a positive index, addition of ledger entries multiplies the factors by the formal binomial series addition law. The ledger entry has the opposite sign from the exponent of 1 - X^n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integraleulerfactors-factor-neg-nat"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_neg_nat"),
                H("factor_neg_nat"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("A ledger entry -a for a natural a at a positive index gives the ordinary power (1 - X^n)^a."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integraleulerfactors-factor-zero"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.factor_zero"),
                H("factor_zero"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("A zero ledger entry gives the identity series."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integraleulerfactors-expand-factor"),
                DeclarationHandle.Create("D5/S3/Arith/NumericalSemigroups/IntegralEulerFactors.expand_factor"),
                H("expand_factor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Semigroups/ciolan2021cyclotomicexponents")),
                Blocks(Paragraph(Text("Substituting X^k for X in a factor of positive index n gives the same ledger entry at index k n, for k>0."))),
                DescribeRole.Theorem)), []));
}
