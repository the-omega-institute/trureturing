using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateFourObservableDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateFourObservable.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-observable determinant ratios at a fixed density state through orthogonal skew compression.",
        H("Four-Observable Compression at a Fixed Density State"),
        Blocks(
            Result("pairing-orthogonal-coordinates", "pairing_orthogonal_coordinates",
                "The alternating form in orthogonal coordinates",
                Disp(new Formula.Aligned([
                    Seq(Call("Re", F.Id("z")), Eq, Call("inner", F.Id("x"), F.Id("y"))),
                    Seq(Call("Im", F.Id("z")), Eq, Call("inner", F.Id("x"), Call("T", F.Id("y")))),
                ])),
                "For a diagonal density matrix, x and y are the weighted covariance coordinates "
                + "of two Hermitian matrices and z is their centered trace pairing. The diagonal "
                + "and both off-diagonal lists use the real orthogonal-sum inner product. On a pair "
                + "with signed coefficient w, T sends (u,v) to (wv,−wu). The compression convention "
                + "places T on the column argument, so its entries have the same orientation as "
                + "the imaginary part of the trace pairing."),
            Result("fixed-state-range-bridge", "fixed_state_range_bridge",
                "Reduction of the attained ratio set to four-frame determinants",
                Disp(Seq(Call("ratios", Rho), Eq, Call("range", Call("detCompression", F.Id("T"))))),
                "For a fixed density matrix, a unitary eigenbasis supplies the diagonal weights "
                + "and leaves both Gram matrices invariant. The real dimension is r(2d−r)−1, "
                + "where r is the density rank and d is the matrix size. A positive-definite "
                + "covariance matrix makes the four-column coordinate map injective. Gram–Schmidt "
                + "on its image writes the matrix of each pulled-back form as SᵀXS for the same "
                + "invertible coordinate change S. The factor det(S) squared therefore cancels in "
                + "the ratio. Every orthonormal frame lifts to Hermitian observables by the "
                + "coordinate surjection followed by inverse unitary conjugation."))));

    private static DocumentBlock.Describe Result(string id, string name, string heading, Formula formula,
        string explanation) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
        StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
