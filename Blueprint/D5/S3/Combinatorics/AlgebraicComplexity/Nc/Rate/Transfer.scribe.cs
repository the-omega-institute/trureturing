using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Rate;

internal sealed class TransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Descent of circuits to an algebraically closed field of the same characteristic", H("Descent of circuits to an algebraically closed field of the same characteristic"),
        Blocks(
            Paragraph(Text("A circuit over a field F for a polynomial with integer coefficients has finitely many constants. F and an algebraically closed field KK of the same characteristic lie in a common ring T. The constants generate a finitely generated KK-algebra in T, which has a homomorphism to KK by Hilbert's Nullstellensatz (Zariski's lemma). The image of the circuit has the same number of gates and computes the same polynomial, now over KK. For approximate circuits the constants are first cut off to Laurent polynomials (Nc/Rate/Truncate.lean) and the homomorphism is applied to their coefficients.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Transfer.mem_range_mapRingHom_subtype"),
                H("mem_range_mapRingHom_subtype"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A Laurent polynomial over T with all coefficients in the subring A comes from a Laurent polynomial over A.")))))));
}
