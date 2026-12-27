using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPActualSmallCapOwnerGroup3Document : IScribeDocumentDefinition
{
    private static readonly Formula[] Data = [
        Eq(Call("ownerFloorWord",Num(1),Num(3),List(new int[] { 0, 18, 8, 28, 21, 11, 23, 3, 30, 1, 15, 7, 39, 38, 5, 19, 24, 31, 34, 12, 9 })),List(new int[] { 94, 125, 161, 161, 166, 166, 166, 166, 166, 166, 166, 166, 166, 166, 136, 136, 166, 138, 138, 166, 166, 166, 157, 150, 158, 166, 166, 166, 137, 131, 150, 157, 166, 166, 166, 166, 166, 166, 161, 161, 166, 135 })),
        Eq(Call("ownerFloorWord",Num(1),Num(3),List(new int[] { 2, 20, 32, 16, 29, 13, 33, 25, 17, 4 })),List(new int[] { 291, 349, 349, 349, 349, 349, 340, 323, 315, 330, 349, 349, 340, 340, 340, 340, 330, 330, 287, 239 })),
        Eq(Call("ownerFloorWord",Num(1),Num(3),List(new int[] { 6, 10, 37, 27, 36, 14, 35, 26, 22 })),List(new int[] { 302, 302, 364, 381, 381, 381, 381, 381, 371, 371, 371, 371, 381, 381, 381, 381, 361, 344 })),
        Eq(Call("ownerFloorWord",Num(1),Num(3),List(new int[] { 40, 58, 48, 68, 61, 51, 63, 43, 70, 41, 55, 47, 79, 78, 45, 59, 67, 76, 54, 75, 66, 62, 46, 50, 77, 64, 71, 74, 52, 49 })),List(new int[] { 82, 87, 110, 110, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 94, 94, 113, 113, 113, 113, 113, 113, 113, 109, 109, 113, 113, 113, 94, 90, 109, 113, 113, 113, 110, 110, 110, 110, 113, 113, 113, 113, 113, 109, 90, 90, 109, 113, 113, 113, 113, 113, 113, 113, 113, 113, 110, 110, 113, 109 })),
        Eq(Call("ownerFloorWord",Num(1),Num(3),List(new int[] { 42, 60, 72, 56, 69, 53, 73, 65, 57, 44 })),List(new int[] { 339, 339, 339, 339, 339, 339, 330, 315, 325, 339, 339, 339, 330, 330, 330, 330, 339, 339, 283, 283 }))
    ];

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact literal owner floor words for actual owner indices 15 through 19.",
        H("Actual small-cap owner word group 3"),
        Blocks(Describe.Lean(
            DescribeId.Create("actual-owner-group-3-words"),
            DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualSmallCapOwnerGroup3.actual_owner_group3_words"),
            H("Five complete literal actual owner floor words"),
            StatementSource.FromAuthor(F.Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For each specified actual orbit row, ownerFloorWord traverses t and the paired faceMove b t, reconstructs the actual cap word, and verifies the entire indexed endpoint word before accepting a positive integer floor. Each list of actual indices is split into small exact decidable private checks and recombined without dropping occurrences. The displayed equalities are exact finite computations, not global co-volume existence."))),
            DescribeRole.Theorem))));
    private static Formula Statement() => Data
        .Aggregate((a,b)=>new Formula.Logic(a,FormulaLogicOperator.And,b));
    private static Formula List(int[] values)=>Call("List",values.Select(v=>(Formula)Num(v)).ToArray());
    private static Formula Num(int value) => F.D(value.ToString(System.Globalization.CultureInfo.InvariantCulture).Select(c => (byte)(c - '0')).ToArray());
    private static Formula Call(string n,params Formula[] a)=>new Formula.Apply(F.Id(n),[..a]);
    private static Formula Eq(Formula a,Formula b)=>new Formula.Relation(a,FormulaRelationOperator.Equal,b);
}
