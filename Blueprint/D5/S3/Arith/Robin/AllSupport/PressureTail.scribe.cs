using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin.AllSupport;

internal sealed class RobinPressureTailDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-sided comparison of the actual Robin pressure and the Chebyshev tail.",
        H("Robin pressure at a real pricing height"),
        Blocks(Describe.Lean(
            DescribeId.Create("robin-pressure-tail-bounds"),
            DeclarationHandle.Create("D5/S3/Arith/Robin/AllSupport/PressureTail.centered_pressure_tail_bounds"),
            H("Same-height pressure bounds"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "At real heights x at least 10000, the negative Chebyshev tail minus the " +
                "centered Robin pressure is bounded below by the all-support prime cost " +
                "and above by six over the square root of x plus four over x. The lower " +
                "estimate applies the valuation-cost ledger to an actual optimizer at x. " +
                "The upper estimate evaluates the prefix lcm at the same price and uses its " +
                "terminal Euler factors, omitted Mertens terms and prime-power contribution."))),
            DescribeRole.Theorem))));
}
