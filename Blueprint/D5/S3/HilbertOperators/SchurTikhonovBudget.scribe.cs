using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class SchurTikhonovBudgetDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HilbertOperators/SchurTikhonovBudget";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive regularization path realizes every positive Schur norm budget.",
        H("Schur minimization with a norm budget"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-unique-budget-pair"),
            DeclarationHandle.Create(Owner + ".exists_unique_budget_pair"),
            H("A unique regularized solution at each radius"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let T be a bounded linear map between real or complex Hilbert spaces and let b "
                    + "lie outside the actual range of A = T*T. For each radius r > 0 there is a unique "
                    + "pair (a, x) with a > 0, (A + aI)x = b, and ‖x‖ = r. The Schur energy "
                    + "‖Tz‖² − 2 Re ⟨b, z⟩ has its unique minimum on the closed radius-r ball at x.")),
                Paragraph(Text(
                    "Coercivity gives a solution x_a for every positive a and bounds a‖x_a‖ by ‖b‖. "
                    + "For 0 < a < c, pair the equation for x_a − x_c with that difference to get "
                    + "‖x_a − x_c‖² ≤ ‖x_a‖² − ‖x_c‖². The squared norms increase strictly as the "
                    + "parameter decreases. Bounded squared norms along a = 1/(n+1) would converge "
                    + "and the comparison would make the solutions Cauchy. Their limit would solve Ax = b. "
                    + "Continuity of the path and the bound at large a then give the parameter for r.")),
                Paragraph(Text(
                    "Expanding the energy difference from x gives ‖T(z − x)‖² + a‖z − x‖² "
                    + "+ a(‖x‖² − ‖z‖²), which is positive for every other point of the ball. "
                    + "Membership of b in the actual range of T* separately characterizes boundedness "
                    + "below of the energy over the whole Hilbert space."))),
            DescribeRole.Theorem))));
}
