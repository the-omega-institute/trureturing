using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.CharacterSums;

internal sealed class DirichletCompletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orders of zeros of nonprincipal Dirichlet completions.",
        H("Analytic multiplicity"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-zero-order"),
                DeclarationHandle.Create(
                    "D5/S3/CharacterSums/DirichletCompletion.completion_zero_order"),
                H("Finite order and positive zero multiplicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                      "For every positive modulus q, nonprincipal chi and complex rho, the "
                    + "analytic order of Fchi at rho is finite, and Fchi(rho) = 0 if and only if "
                    + "its natural analytic order is positive. Primitivity is unnecessary. Entire "
                    + "continuation and the nonzero value at two exclude local identical vanishing "
                    + "by analytic continuation."))),
                DescribeRole.Theorem))));
}
