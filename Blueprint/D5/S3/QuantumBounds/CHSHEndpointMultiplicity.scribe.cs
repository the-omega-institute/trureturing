using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class CHSHEndpointMultiplicityDocument : IScribeDocumentDefinition
{
    private static Formula Multiplicity(params Formula[] value) =>
        Seq(F.Id("m"), Open, Seq(value), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two local anticommutator kernels determine the multiplicities of the signed CHSH endpoints.",
        H("CHSH Endpoint Multiplicities"),
        Blocks(
            Paragraph(Text("Let each party have a pair of Hermitian involutions on a finite complex " +
                "matrix index type with decidable equality. The two index types may be different or " +
                "empty. Write S for the CHSH matrix and m(s) for the complex dimension of its " +
                "eigenspace at s. The letters a and b denote the complex kernel dimensions of " +
                "the two local anticommutators.")),
            Paragraph(Text("Both conditions on the local observables matter. Replacing one observable by zero, "
                + "leaving Z as its partner and using the Pauli pair Z and X at the other site, gives both "
                + "local nullities two but CHSH square equal to twice the identity. For Hermiticity, "
                + "take A₀ = B₀ = Z, A₁ = (3iZ + 5X)/4 and B₁ = (3Z + 4X)/5. All four square to the identity. "
                + "Both anticommutators are invertible, while the local commutators multiplied by i "
                + "have spectra ±5/2 and ±8/5, so their tensor product has eigenvalue four. The sign "
                + "exchange gives both CHSH endpoints in that sector. Swapping the settings or the parties "
                + "gives examples for the other assumptions. These examples follow by exact algebra.")),
            Describe.Lean(
                DescribeId.Create("signed-endpoint-multiplicities"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/CHSHEndpointMultiplicity.endpointMultiplicity"),
                H("The signed CHSH endpoints have multiplicity determined by the two local kernels"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(2), Sp, Mid, Sp, F.Id("a"), Sp, Land, Sp, D(2), Sp, Mid, Sp, F.Id("b"), Sp, Land, Sp,
                    D(4), Multiplicity(D(2), Sqrt, Grp(D(2))), Eq, F.Id("a"), F.Id("b"), Sp, Land, Sp,
                    D(4), Multiplicity(Minus, D(2), Sqrt, Grp(D(2))), Eq, F.Id("a"), F.Id("b")))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(
                    "D5/L/BellInequalities/kiukaswerner2010position")),
                Blocks(Paragraph(Text("The local anticommutator and the Hermitian multiple of " +
                    "the commutator have squared sum four times the identity. The kernel of " +
                    "the anticommutator is exhausted by the two extremal commutator sectors. " +
                    "Conjugation by the first local involution exchanges those sectors. The " +
                    "two same-sign products give exactly the area-four eigenspace. The CHSH " +
                    "balance law then gives both multiplicities."))),
                DescribeRole.Theorem))));
}
