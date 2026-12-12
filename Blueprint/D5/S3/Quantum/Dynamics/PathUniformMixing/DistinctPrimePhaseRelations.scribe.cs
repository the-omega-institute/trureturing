using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class DistinctPrimePhaseRelationsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shared path phase orbit is dense in the set cut out by equality of the two phase products.",
        H("Common phase orbit for distinct odd prime paths"),
        Blocks(
            Describe.Lean(DescribeId.Create("prime-grid-orbit"), DeclarationHandle.Create(Prefix + "primeGridOrbit"),
                H("Common-time even-mode orbit"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For path denominators p and q, the orbit uses the same real time for the two even-mode frequency lists. A coordinate at index j for denominator r is the circle phase with angle 2t cos(2πj/r), where 1 ≤ j ≤ ⌊r/2⌋."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("closure-positive-prime-grid-orbit"),
                DeclarationHandle.Create(Prefix + "closure_positive_primeGridOrbit"),
                H("Equal products characterize the closure"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For distinct odd primes p and q, the closure of the strictly positive-time orbit consists exactly of the pairs of tuples with equal coordinate products.")),
                    Paragraph(Text("Over the cyclotomic field of the other conductor, the minimal polynomial of a prime-order root is the prime cyclotomic polynomial. The only polynomial relations of degree below the prime are its constant multiples. Applying this to the two symmetric coefficient lists forces every mixed integer zero relation to have one common coefficient on the left and its negative on the right. The resulting character condition is equality of the two products."))),
                DescribeRole.Theorem))));
}
