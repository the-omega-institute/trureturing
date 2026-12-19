using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.CompactModulus;

internal sealed class CompactModulusReflexivityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/CompactModulus/Reflexivity";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/kasyanov2026compactmoduli");
    private static readonly LibraryNoteRef Paul = LibraryNoteRef.Create("D5/L/Analysis/paul1989weakcompactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every nonreflexive real Banach space admits the triangular obstruction.",
        H("The universal compact-modulus property forces reflexivity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("surjective-inclusion-of-universal"),
                DeclarationHandle.Create(Module + ".surjective_inclusion_of_universal"),
                H("Necessity of reflexivity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, Paul),
                Blocks(
                    Paragraph(Text("For a real Banach space the universal compact-modulus property forces the canonical map into the continuous bidual to be surjective.")),
                    Paragraph(Text("Choose a norm-one bidual element outside the closed canonical image. Its norm distance from that image is positive. Restrict it to the functionals annihilating the preceding vectors and extend by Hahn–Banach. The difference factors through a finite coordinate space, so it is evaluation at a linear combination of the preceding vectors. The norm of the restriction is consequently bounded below by the distance to the canonical image.")),
                    Paragraph(Text("Finite-coordinate separation puts the bidual evaluation vector in the closure of the image of the primal unit ball. This gives the next unit-ball vector with all the desired initial evaluations. Iteration gives the triangular array. A weak-star cluster point of the dual unit-ball sequence vanishes on its test vectors. If all the sequence’s evaluations at a point exceeded the positive threshold, the cluster-point evaluation would be at least that threshold.")),
                    Paragraph(Text("The triangular obstruction rules out the defining estimate. Kasyanov’s Theorem 3.4 gives the sufficient direction in the paper. The Proposition and Theorem 3 on page 457 of Paúl provide an earlier route from weak functional boundedness to relative weak compactness."))),
                DescribeRole.Theorem))));
}
