using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class CircuitPhiDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, proof of Lemma lem:circuit: the clause sum Φ", H("The paper, proof of Lemma lem:circuit: the clause sum Φ"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/CircuitPhi.lem_circuit_phi"),
                H("lem_circuit_phi"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: proof of Lemma lem:circuit, Φ.** A clause sum with at most 1600 B⁹ literals, weights that are constants or variables, degree at most N, and the automaton's value at the code of every word of fewer than N symbols: what the proof uses of Φ. (\"It has degree at most n, and at the code of a word it takes that word's value ... This has v^O(1) literals.\") B is the sum of the numbers of steps, places, states, symbols and tapes. That Φ is the printed sum over words is not stated.")))))));
}
