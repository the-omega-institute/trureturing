using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateObservableGramDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateObservableGram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The centered GNS pairing supplies both Gram forms at a finite density state.",
        H("Fixed-State Observable Gram Forms"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-state-gram-identities"),
                DeclarationHandle.Create(Owner + "fixed_state_gram_identities"),
                H("Covariance, commutator and the null space"),
                StatementSource.FromAuthor(IdentitiesFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Center a Hermitian observable by subtracting its state "
                    + "expectation times the identity. Multiplication by the positive square root "
                    + "of the density matrix then gives its GNS vector. Cyclicity of trace "
                    + "identifies the weighted cross pairing with its Hilbert–Schmidt pairing. "
                    + "The expected commutator is twice the imaginary unit times the imaginary "
                    + "part of that pairing. Zero variance is equivalent to a zero GNS vector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-state-joint-gram"),
                DeclarationHandle.Create(Owner + "fixed_state_joint_gram"),
                H("The joint Gram matrix"),
                StatementSource.FromAuthor(JointFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any family of Hermitian observables at the same state, "
                    + "the covariance and alternating matrices are the entrywise real and "
                    + "imaginary parts of its centered GNS Gram matrix."))),
                DescribeRole.Theorem))));

    private static Formula IdentitiesFormula()
    {
        Formula a = F.Id("A");
        Formula b = F.Id("B");
        Formula z = Call("pairing", Rho, a, b);
        Formula u = Call("gnsVector", Rho, a);
        Formula v = Call("gnsVector", Rho, b);
        Formula norm = Seq(Vert, u, Vert, Caret, Grp(D(2)));
        Formula commutator = Seq(a, b, Minus, b, a);
        return Disp(new Formula.Aligned([
            Seq(z, Eq, Call("Tr", Seq(Call("adjoint", u), v))),
            Seq(Call("Tr", Seq(Call("densityMatrix", Rho), Open, commutator, Close)),
                Eq, D(2), F.Id("i"), Call("Im", z)),
            Seq(Call("Re", Call("pairing", Rho, a, a)), Eq, norm),
            Seq(Call("Re", Call("pairing", Rho, a, a)), Eq, D(0), Sp,
                Leftrightarrow, Sp, u, Eq, D(0)),
        ]));
    }

    private static Formula JointFormula() => Disp(new Formula.Aligned([
        Seq(Call("Z", F.Id("i"), F.Id("j")), Eq,
            Call("Tr", Seq(
                Call("adjoint", Call("gnsVector", Rho, Call("A", F.Id("i")))),
                Call("gnsVector", Rho, Call("A", F.Id("j")))))),
        Seq(Call("covariance", Rho, F.Id("A")), Eq, Call("map", F.Id("Z"), F.Id("Re")),
            Sp, Land, Sp,
            Call("alternating", Rho, F.Id("A")), Eq, Call("map", F.Id("Z"), F.Id("Im"))),
    ]));
}
