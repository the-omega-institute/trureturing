using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class DissipativeObservableDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded time-dependent observable has an exact dissipative Schrödinger derivative.",
        H("Dissipative observable derivative"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("observable-derivative"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/DissipativeObservable.observable_derivative"),
                H("Observable derivative under dissipative Schrödinger evolution"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a complex inner-product space, bounded symmetric Hamiltonian and dissipative operators, and a differentiable state and observable, the observable expectation has an exact derivative.")),
                    Paragraph(Text("It consists of the explicit time derivative of the observable, the imaginary unit times the Hamiltonian commutator, and the dissipative anticommutator. The identity applies to bounded occupation sections.")),
                    Paragraph(Text("The radiation occupation-dissipation argument uses this identity before passing to the weighted variational Hilbert scale by a separate limiting argument."))),
                DescribeRole.Theorem)
        ), []));
}
