using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class BalancedOnePhotonSectorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full balanced one-photon sector is antisymmetric.",
        H("A closed infinite-dimensional antisymmetric sector"),
        Blocks(Describe.Lean(
            DescribeId.Create("balanced-one-photon-balanced-one-photon-skew"),
            DeclarationHandle.Create("D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonSector.balanced_one_photon_skew"),
            H("Every full-space system vector"),
            StatementSource.FromAuthor(new Formula.BindMany(FormulaQuantifier.ForAll,
                [V("v", F.Id("H")), V("p", F.Id("Nat")), V("q", F.Id("Nat"))],
                Equal(Call("coordinate", Call("balancedOutput", F.Id("v")), F.Id("p"), F.Id("q")),
                    Call("negate", Call("coordinate", Call("balancedOutput", F.Id("v")), F.Id("q"), F.Id("p")))))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("H is lp(Function.const(Nat,Complex),2). balancedOutput(v) is beamSplitter(1/2) applied to tensor(v,lp.single 2 1 1). coordinate(w,p,q) means w(p)(q), with the environment in the outer coordinate. The domain contains every vector of the completed Hilbert space, with arbitrary support and energy.")),
                Paragraph(Text("The finite occupation expansion is antisymmetric by reversing the binomial index. The environment-one-photon embedding is lp.single in the outer coordinate and is a continuous linear map. Equality of the two coordinate functionals therefore extends from occupation vectors to the entire Hilbert space. The intersection of their closed kernels is the closed antisymmetric sector.")),
                Paragraph(Text("The sign uses the pinned rotation (t z1-r z2,r z1+t z2). Its environment-one-photon creation polynomial is antisymmetric. An environment input parity factor cannot be omitted from a full-unitary swap identity. This sector identity alone asserts no marginal half-cap or entropy minimization."))),
            DescribeRole.Theorem))));
    private static Formula.BoundVariable V(string n, Formula t) => new(FormulaIdentifier.Create(n), t);
}
