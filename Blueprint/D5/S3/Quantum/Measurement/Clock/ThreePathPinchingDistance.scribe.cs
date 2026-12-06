using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Clock;

internal sealed class ThreePathPinchingDistanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can any choice of path phases and scalar rate reproduce a three-path quantum state?",
        H("Trace distance from the rephased scalar pinching family"),
        Blocks(
            Node("target", "target", "State in its ordered eigenbasis",
                "The coordinates are those of an orthonormal eigenbasis. The diagonal entries p≥q≥r≥0 sum to one. U takes these coordinates to the physical path basis.", DescribeRole.Definition),
            Node("model", "model", "Complete matrix of a rephased model",
                "A normalized column x gives the model bI+(1−3b)xx†. The scalar dephasing rate is η=3b. The two lower eigenvalues both equal b for 0≤b≤1/3.", DescribeRole.Definition),
            Node("phases", "Rephased", "Path amplitudes under free phase shifts",
                "Require x to be normalized and explicitly choose three unit complex phases. Each path component of Ux equals its phase times the corresponding entry of the first column of U. At a nonzero site, division of the two components gives a unit phase. At a zero site both components vanish. When the first column is a flat Fourier vector the condition describes all independent rephasings of an equal-amplitude source.", DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sharp"), DeclarationHandle.Create(Module+"sharp"),
                H("Attained minimum, equality of models and a rate estimate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Quantum/limathias1999lidskii")),
                Blocks(
                    Paragraph(Text("Half the trace norm of the full difference attains its minimum (q−r)/2. Testing the lowest eigenvector against the model gives a difference at least b−r. A second test lies in the top two-dimensional eigenspace and is orthogonal to the model column. Its probability difference is at least q−b. Both tests are genuine rank-one effects whose complements are positive.")),
                    Paragraph(Text("The larger lower bound is (q−r)/2+|b−(q+r)/2|. This identifies the unique optimum b and gives a rate-error budget for a nearly optimal fit. Choose x as the first coordinate and b=(q+r)/2. The difference then has diagonal entries 0,(q−r)/2,−(q−r)/2. The two matrices can be equal exactly when q=r, including the maximally mixed and pure endpoints.")),
                    Paragraph(Text("The Lidskii–Mirsky–Wielandt eigenvalue inequality supplies classical spectral background. The direct proof here uses the repository's binary-effect bound and positive-majorant bound for trace norm. Applying it to a physical three-way clock assumes the prescribed path phases can be varied and the chosen largest eigenvector has the given path moduli. The formal theorem takes the ordered eigenvalues as input."))), DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string body, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module+name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(body))), role);
}
