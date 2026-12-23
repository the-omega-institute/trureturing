using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic;

internal sealed class BooleanORSupportDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/BooleanORSupport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal-length replacements characterize eventual simulation and bound OR entropy.",
        H("When an enlarged OR rule follows the original trajectories"),
        Blocks(
            Describe.Lean(DescribeId.Create("step"), DeclarationHandle.Create(Owner + "step"),
                H("Boolean update"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite support specifies the offsets inspected at each site. The output is true if any inspected site is true. Iteration replaces the support by its repeated sumset."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("replacements"), DeclarationHandle.Create(Owner + "Replacements"),
                H("Matching length and displacement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each offset of the larger support, a positive number of copies must have the same sum as equally many original steps. For instance two steps of size one can be exchanged for zero and two."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("simulates"), DeclarationHandle.Create(Owner + "Simulates"),
                H("Uniform time of agreement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A single startup time works for every initial configuration. From that time onward the smaller rule reproduces the whole trajectory when initialized at the reached state."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("simulation-iff"), DeclarationHandle.Create(Owner + "simulation_iff"),
                H("A criterion for nested supports"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Insert one offset at a time. Once enough steps are taken, either an original step appears or the repeated new step can be replaced. The startup times add. Conversely, probe a single lit site to obtain an equality of sumsets. Repeatedly extract an original step from an offset plus a residual sum. A residual repeats in this finite set. Cancellation along the cycle gives the required replacement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("entropy-of-tail"), DeclarationHandle.Create(Owner + "entropy_of_tail"),
                H("The entropy cost of a finite prefix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On each finite observation window, encode a trace by its startup block and the trace of the second dynamics from the reached state. The code is injective. For a fixed window the block contributes a constant factor, which disappears in the exponential growth rate. Take the supremum over windows."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Enlarging support cannot increase entropy under replacement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the uniform agreement criterion to the two Boolean rules and then the trace bound. Adding the midpoint to two offsets preserves the comparison because two midpoint steps have the displacement of one step of each original kind."))),
                DescribeRole.Theorem))));
}
