using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin.AllSupport;

internal sealed class RobinPressureInventoryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual integer inventory supplies the correction to the Chebyshev tail.",
        H("Robin pressure and the excess prime inventory"),
        Blocks(Describe.Lean(
            DescribeId.Create("robin-pressure-inventory-tail"),
            DeclarationHandle.Create(
                "D5/S3/Arith/Robin/AllSupport/PressureInventory.pressure_eq_theta_and_inventory_tails"),
            H("Exact pressure correction"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "At every real pricing height at least two, the excess of the strict optimizer's " +
                "logarithmic inventory over the Chebyshev function is absolutely integrable against " +
                "the activation density on the upper tail. The centered pressure plus the " +
                "signed Chebyshev tail equals the negative of this inventory integral. " +
                "The finite-interval identity uses the pressure integral through every activation event, " +
                "and the square-root bound on the inventory supplies convergence at infinity."))),
            DescribeRole.Theorem))));
}
