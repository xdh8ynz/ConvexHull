/*********************************************************************************

              Программа, решающая задачу построения выпуклой оболочки
                конечного множества точек в трёхмерном пространстве.


**********************************************************************************/


#include <iostream>
#include <vector>
#include <string>
#include <fstream>
#include <cmath>
#include <numeric>
#include <algorithm>
#include <iomanip>
#include <stdlib.h>
#include <math.h>

#define EPS 0.001

using namespace std;


// Функция, реализующая вычисление НОД двух чисел,
// использующая остаток от деления
long long int nod(long long int a, long long int b)
{
    while (1)
    {
        if (a == 0)
            return b;
        b %= a;
        if (b == 0)
            return a;
        a %= b;
    }
}


// Функция, реализующая вычисление НОК двух чисел
long long int nok(long long int a, long long int b)
{
    return (a*b)/nod(a,b);
}

// Вспомогательная функция для вычисления НОК нескольких чисел
long long int lcm_(long long int a, long long int b)
{
    long long int tmp = nod(a,b);
    return tmp ? (a / tmp * b) : 0;
}


//********ВСПОМОГАТЕЛЬНЫЕ ФУНКЦИИ ДЛЯ ЗАДАНИЯ A*************//

// Функция, реализующая нахождение определителя (метод Лапласа)
long long determinant(long long** matrix, int n)
{
	long long det = 0;
	long long sign = 1;

	// Базовый случай: матрица 1x1
	if (n == 1)
    {
		det = matrix[0][0];
	}
	// Базовый случай: матрица 2x2
	else if (n == 2)
	{
		det = (matrix[0][0] * matrix[1][1])
			- (matrix[0][1] * matrix[1][0]);
	}

	// Рекурсивная обработка оставшихся случаях
	else
	{
		for (int i = 0; i < n; i++)
		{
			long long** cofactor = new long long* [n - 1];
			for (int j = 0; j < n - 1; j++)
            {
				cofactor[j] = new long long int[n - 1];
			}
			long long sub_i = 0, sub_j = 0;
			for (int j = 1; j < n; j++)
			{
				for (int k = 0; k < n; k++)
				{
					if (k == i)
					{
						continue;
					}
					cofactor[sub_i][sub_j] = matrix[j][k];
					sub_j++;
				}
				sub_i++;
				sub_j = 0;
			}

			det += sign * matrix[0][i]
				* determinant(cofactor, n - 1);
			sign = -sign;
			for (int j = 0; j < n - 1; j++)
            {
				delete[] cofactor[j];
			}
			delete[] cofactor;
		}
	}

	return det;
}

// Функция, реализующая поиск коэффициентов характеристического многочлена
void search_for_coefficients(vector <vector <long long int>> A,
                             vector <long long int> &polynom, int n, long long int zn)
{
    int pos = 0, flag = n - 1, st = 0;
    long long int S = 0;

    if (n % 2 == 0)
    {
        st = 1;
    }

    if (st == 1)
        polynom[pos++] = 1;
    else
        polynom[pos++] = -1;

    // S1 = tr(A)
    for (int i=0; i<n; ++i)
    {
        S += A[i][i];
    }
    if (st == 1)
        S *= -1;
    polynom[pos++] = S;

    // S2 - сумма главных миноров 2x2
    if (flag == 0)
        return;
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            long long** a2 = new long long* [2];
            for (int i = 0; i < 2; i++)
            {
                a2[i] = new long long[2];
            }

            a2[0][0] = A[i][i];
            a2[0][1] = A[i][j];
            a2[1][0] = A[j][i];
            a2[1][1] = A[j][j];
            S += determinant(a2, 2);
        }
    }
    if (st == 0)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S3 - сумма главных миноров 3x3
    if (flag == 0)
        return;
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            for (int k=j+1; k<n; ++k)
            {
                long long** a3 = new long long* [3];
                for (int i = 0; i < 3; i++)
                {
                    a3[i] = new long long[3];
                }
                a3[0][0] = A[i][i]; a3[0][1] = A[i][j]; a3[0][2] = A[i][k];
                a3[1][0] = A[j][i]; a3[1][1] = A[j][j]; a3[1][2] = A[j][k];
                a3[2][0] = A[k][i]; a3[2][1] = A[k][j]; a3[2][2] = A[k][k];
                S += determinant(a3,3);
            }
        }
    }
    if (st == 1)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S4 - сумма главных миноров порядка 4x4
    if (flag == 0)
        return;
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            for (int k=j+1; k<n; ++k)
            {
                for (int m=k+1; m<n; ++m)
                {
                    long long** a4 = new long long* [4];
                    for (int i = 0; i < 4; i++)
                    {
                        a4[i] = new long long[4];
                    }
                    a4[0][0] = A[i][i]; a4[0][1] = A[i][j]; a4[0][2] = A[i][k]; a4[0][3] = A[i][m];
                    a4[1][0] = A[j][i]; a4[1][1] = A[j][j]; a4[1][2] = A[j][k]; a4[1][3] = A[j][m];
                    a4[2][0] = A[k][i]; a4[2][1] = A[k][j]; a4[2][2] = A[k][k]; a4[2][3] = A[k][m];
                    a4[3][0] = A[m][i]; a4[3][1] = A[m][j]; a4[3][2] = A[m][k]; a4[3][3] = A[m][m];
                    S += determinant(a4,4);
                }
            }
        }
    }
    if (st == 0)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S5 - сумма главных миноров порядка 5x5
    if (flag == 0)
    {
        return;
    }
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            for (int k=j+1; k<n; ++k)
            {
                for (int m=k+1; m<n; ++m)
                {
                    for (int l=m+1; l<n; ++l)
                    {
                        long long** a5 = new long long* [5];
                        for (int i = 0; i < 5; i++)
                        {
                            a5[i] = new long long[5];
                        }
                        a5[0][0] = A[i][i]; a5[0][1] = A[i][j]; a5[0][2] = A[i][k]; a5[0][3] = A[i][m]; a5[0][4] = A[i][l];
                        a5[1][0] = A[j][i]; a5[1][1] = A[j][j]; a5[1][2] = A[j][k]; a5[1][3] = A[j][m]; a5[1][4] = A[j][l];
                        a5[2][0] = A[k][i]; a5[2][1] = A[k][j]; a5[2][2] = A[k][k]; a5[2][3] = A[k][m]; a5[2][4] = A[k][l];
                        a5[3][0] = A[m][i]; a5[3][1] = A[m][j]; a5[3][2] = A[m][k]; a5[3][3] = A[m][m]; a5[3][4] = A[m][l];
                        a5[4][0] = A[l][i]; a5[4][1] = A[l][j]; a5[4][2] = A[l][k]; a5[4][3] = A[l][m]; a5[4][4] = A[l][l];
                        S += determinant(a5,5);
                    }
                }
            }
        }
    }
    if (st == 1)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S6 - сумма главных миноров порядка 6x6
    if (flag == 0)
    {
        return;
    }
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            for (int k=j+1; k<n; ++k)
            {
                for (int m=k+1; m<n; ++m)
                {
                    for (int l=m+1; l<n; ++l)
                    {
                        for (int o=l+1; o<n; ++o)
                        {
                            long long** a6 = new long long* [6];
                            for (int i = 0; i < 6; i++)
                            {
                                a6[i] = new long long[6];
                            }
                            a6[0][0] = A[i][i]; a6[0][1] = A[i][j]; a6[0][2] = A[i][k]; a6[0][3] = A[i][m]; a6[0][4] = A[i][l]; a6[0][5] = A[i][o];
                            a6[1][0] = A[j][i]; a6[1][1] = A[j][j]; a6[1][2] = A[j][k]; a6[1][3] = A[j][m]; a6[1][4] = A[j][l]; a6[1][5] = A[j][o];
                            a6[2][0] = A[k][i]; a6[2][1] = A[k][j]; a6[2][2] = A[k][k]; a6[2][3] = A[k][m]; a6[2][4] = A[k][l]; a6[2][5] = A[k][o];
                            a6[3][0] = A[m][i]; a6[3][1] = A[m][j]; a6[3][2] = A[m][k]; a6[3][3] = A[m][m]; a6[3][4] = A[m][l]; a6[3][5] = A[m][o];
                            a6[4][0] = A[l][i]; a6[4][1] = A[l][j]; a6[4][2] = A[l][k]; a6[4][3] = A[l][m]; a6[4][4] = A[l][l]; a6[4][5] = A[l][o];
                            a6[5][0] = A[o][i]; a6[5][1] = A[o][j]; a6[5][2] = A[o][k]; a6[5][3] = A[o][m]; a6[5][4] = A[o][l]; a6[5][5] = A[o][o];
                            S += determinant(a6,6);
                        }
                    }
                }
            }
        }
    }
    if (st == 0)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S7 - сумма главных миноров порядка 7x7
    if (flag == 0)
        return;
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            for (int k=j+1; k<n; ++k)
            {
                for (int m=k+1; m<n; ++m)
                {
                    for (int l=m+1; l<n; ++l)
                    {
                        for (int o=l+1; o<n; ++o)
                        {
                            for (int p=o+1; p<n; ++p)
                            {
                                long long** a7 = new long long* [7];
                                for (int i = 0; i < 7; i++)
                                {
                                    a7[i] = new long long[7];
                                }
                                a7[0][0] = A[i][i]; a7[0][1] = A[i][j]; a7[0][2] = A[i][k]; a7[0][3] = A[i][m]; a7[0][4] = A[i][l]; a7[0][5] = A[i][o]; a7[0][6] = A[i][p];
                                a7[1][0] = A[j][i]; a7[1][1] = A[j][j]; a7[1][2] = A[j][k]; a7[1][3] = A[j][m]; a7[1][4] = A[j][l]; a7[1][5] = A[j][o]; a7[1][6] = A[j][p];
                                a7[2][0] = A[k][i]; a7[2][1] = A[k][j]; a7[2][2] = A[k][k]; a7[2][3] = A[k][m]; a7[2][4] = A[k][l]; a7[2][5] = A[k][o]; a7[2][6] = A[k][p];
                                a7[3][0] = A[m][i]; a7[3][1] = A[m][j]; a7[3][2] = A[m][k]; a7[3][3] = A[m][m]; a7[3][4] = A[m][l]; a7[3][5] = A[m][o]; a7[3][6] = A[m][p];
                                a7[4][0] = A[l][i]; a7[4][1] = A[l][j]; a7[4][2] = A[l][k]; a7[4][3] = A[l][m]; a7[4][4] = A[l][l]; a7[4][5] = A[l][o]; a7[4][6] = A[l][p];
                                a7[5][0] = A[o][i]; a7[5][1] = A[o][j]; a7[5][2] = A[o][k]; a7[5][3] = A[o][m]; a7[5][4] = A[o][l]; a7[5][5] = A[o][o]; a7[5][6] = A[o][p];
                                a7[6][0] = A[p][i]; a7[6][1] = A[p][j]; a7[6][2] = A[p][k]; a7[6][3] = A[p][m]; a7[6][4] = A[p][l]; a7[6][5] = A[p][o]; a7[6][6] = A[p][p];
                                S += determinant(a7,7);
                            }
                        }

                    }
                }
            }
        }
    }
    if (st == 1)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S8 - сумма главных миноров порядка 8x8
    if (flag == 0)
        return;
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            for (int k=j+1; k<n; ++k)
            {
                for (int m=k+1; m<n; ++m)
                {
                    for (int l=m+1; l<n; ++l)
                    {
                        for (int o=l+1; o<n; ++o)
                        {
                            for (int p=o+1; p<n; ++p)
                            {
                                for (int r=p+1; r<n; ++r)
                                {
                                    long long** a8 = new long long* [8];
                                    for (int i = 0; i < 8; i++)
                                    {
                                        a8[i] = new long long[8];
                                    }
                                    a8[0][0] = A[i][i]; a8[0][1] = A[i][j]; a8[0][2] = A[i][k]; a8[0][3] = A[i][m]; a8[0][4] = A[i][l]; a8[0][5] = A[i][o]; a8[0][6] = A[i][p]; a8[0][7] = A[i][r];
                                    a8[1][0] = A[j][i]; a8[1][1] = A[j][j]; a8[1][2] = A[j][k]; a8[1][3] = A[j][m]; a8[1][4] = A[j][l]; a8[1][5] = A[j][o]; a8[1][6] = A[j][p]; a8[1][7] = A[j][r];
                                    a8[2][0] = A[k][i]; a8[2][1] = A[k][j]; a8[2][2] = A[k][k]; a8[2][3] = A[k][m]; a8[2][4] = A[k][l]; a8[2][5] = A[k][o]; a8[2][6] = A[k][p]; a8[2][7] = A[k][r];
                                    a8[3][0] = A[m][i]; a8[3][1] = A[m][j]; a8[3][2] = A[m][k]; a8[3][3] = A[m][m]; a8[3][4] = A[m][l]; a8[3][5] = A[m][o]; a8[3][6] = A[m][p]; a8[3][7] = A[m][r];
                                    a8[4][0] = A[l][i]; a8[4][1] = A[l][j]; a8[4][2] = A[l][k]; a8[4][3] = A[l][m]; a8[4][4] = A[l][l]; a8[4][5] = A[l][o]; a8[4][6] = A[l][p]; a8[4][7] = A[l][r];
                                    a8[5][0] = A[o][i]; a8[5][1] = A[o][j]; a8[5][2] = A[o][k]; a8[5][3] = A[o][m]; a8[5][4] = A[o][l]; a8[5][5] = A[o][o]; a8[5][6] = A[o][p]; a8[5][7] = A[o][r];
                                    a8[6][0] = A[p][i]; a8[6][1] = A[p][j]; a8[6][2] = A[p][k]; a8[6][3] = A[p][m]; a8[6][4] = A[p][l]; a8[6][5] = A[p][o]; a8[6][6] = A[p][p]; a8[6][7] = A[p][r];
                                    a8[7][0] = A[r][i]; a8[7][1] = A[r][j]; a8[7][2] = A[r][k]; a8[7][3] = A[r][m]; a8[7][4] = A[r][l]; a8[7][5] = A[r][o]; a8[7][6] = A[r][p]; a8[7][7] = A[r][r];
                                    S += determinant(a8,8);
                                }
                            }
                        }

                    }
                }
            }
        }
    }
    if (st == 0)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S9 - сумма главных миноров порядка 9x9
    if (flag == 0)
    {
        return;
    }
    S = 0;
    for (int i=0; i<n; ++i)
    {
        for (int j=i+1; j<n; ++j)
        {
            for (int k=j+1; k<n; ++k)
            {
                for (int m=k+1; m<n; ++m)
                {
                    for (int l=m+1; l<n; ++l)
                    {
                        for (int o=l+1; o<n; ++o)
                        {
                            for (int p=o+1; p<n; ++p)
                            {
                                for (int r=p+1; r<n; ++r)
                                {
                                    for (int s=r+1; s<n; ++s)
                                    {
                                        long long** a9 = new long long* [9];
                                        for (int i = 0; i < 9; i++)
                                        {
                                            a9[i] = new long long[9];
                                        }
                                        a9[0][0] = A[i][i]; a9[0][1] = A[i][j]; a9[0][2] = A[i][k]; a9[0][3] = A[i][m]; a9[0][4] = A[i][l]; a9[0][5] = A[i][o]; a9[0][6] = A[i][p]; a9[0][7] = A[i][r]; a9[0][8] = A[i][s];
                                        a9[1][0] = A[j][i]; a9[1][1] = A[j][j]; a9[1][2] = A[j][k]; a9[1][3] = A[j][m]; a9[1][4] = A[j][l]; a9[1][5] = A[j][o]; a9[1][6] = A[j][p]; a9[1][7] = A[j][r]; a9[1][8] = A[j][s];
                                        a9[2][0] = A[k][i]; a9[2][1] = A[k][j]; a9[2][2] = A[k][k]; a9[2][3] = A[k][m]; a9[2][4] = A[k][l]; a9[2][5] = A[k][o]; a9[2][6] = A[k][p]; a9[2][7] = A[k][r]; a9[2][8] = A[k][s];
                                        a9[3][0] = A[m][i]; a9[3][1] = A[m][j]; a9[3][2] = A[m][k]; a9[3][3] = A[m][m]; a9[3][4] = A[m][l]; a9[3][5] = A[m][o]; a9[3][6] = A[m][p]; a9[3][7] = A[m][r]; a9[3][8] = A[m][s];
                                        a9[4][0] = A[l][i]; a9[4][1] = A[l][j]; a9[4][2] = A[l][k]; a9[4][3] = A[l][m]; a9[4][4] = A[l][l]; a9[4][5] = A[l][o]; a9[4][6] = A[l][p]; a9[4][7] = A[l][r]; a9[4][8] = A[l][s];
                                        a9[5][0] = A[o][i]; a9[5][1] = A[o][j]; a9[5][2] = A[o][k]; a9[5][3] = A[o][m]; a9[5][4] = A[o][l]; a9[5][5] = A[o][o]; a9[5][6] = A[o][p]; a9[5][7] = A[o][r]; a9[5][8] = A[o][s];
                                        a9[6][0] = A[p][i]; a9[6][1] = A[p][j]; a9[6][2] = A[p][k]; a9[6][3] = A[p][m]; a9[6][4] = A[p][l]; a9[6][5] = A[p][o]; a9[6][6] = A[p][p]; a9[6][7] = A[p][r]; a9[6][8] = A[p][s];
                                        a9[7][0] = A[r][i]; a9[7][1] = A[r][j]; a9[7][2] = A[r][k]; a9[7][3] = A[r][m]; a9[7][4] = A[r][l]; a9[7][5] = A[r][o]; a9[7][6] = A[r][p]; a9[7][7] = A[r][r]; a9[7][8] = A[r][s];
                                        a9[8][0] = A[s][i]; a9[8][1] = A[s][j]; a9[8][2] = A[s][k]; a9[8][3] = A[s][m]; a9[8][4] = A[s][l]; a9[8][5] = A[s][o]; a9[8][6] = A[s][p]; a9[8][7] = A[s][r]; a9[8][8] = A[s][s];
                                        S += determinant(a9,9);
                                    }
                                }
                            }
                        }

                    }
                }
            }
        }
    }
    if (st == 1)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;

    // S10 - сумма главных миноров 10x10 (такой минор может быть один,
    // т.к. 10 - максимальный размер матрицы)
    if (flag == 0)
        return;
    S = 0;
    long long** a10 = new long long* [10];
    for (int i = 0; i < 10; i++)
    {
        a10[i] = new long long[10];
    }
    a10[0][0] = A[0][0]; a10[0][1] = A[0][1]; a10[0][2] = A[0][2]; a10[0][3] = A[0][3]; a10[0][4] = A[0][4]; a10[0][5] = A[0][5]; a10[0][6] = A[0][6]; a10[0][7] = A[0][7]; a10[0][8] = A[0][8]; a10[0][9] = A[0][9];
    a10[1][0] = A[1][0]; a10[1][1] = A[1][1]; a10[1][2] = A[1][2]; a10[1][3] = A[1][3]; a10[1][4] = A[1][4]; a10[1][5] = A[1][5]; a10[1][6] = A[1][6]; a10[1][7] = A[1][7]; a10[1][8] = A[1][8]; a10[1][9] = A[1][9];
    a10[2][0] = A[2][0]; a10[2][1] = A[2][1]; a10[2][2] = A[2][2]; a10[2][3] = A[2][3]; a10[2][4] = A[2][4]; a10[2][5] = A[2][5]; a10[2][6] = A[2][6]; a10[2][7] = A[2][7]; a10[2][8] = A[2][8]; a10[2][9] = A[0][9];
    a10[3][0] = A[3][0]; a10[3][1] = A[3][1]; a10[3][2] = A[3][2]; a10[3][3] = A[3][3]; a10[3][4] = A[3][4]; a10[3][5] = A[3][5]; a10[3][6] = A[3][6]; a10[3][7] = A[3][7]; a10[3][8] = A[3][8]; a10[3][9] = A[0][9];
    a10[4][0] = A[4][0]; a10[4][1] = A[4][1]; a10[4][2] = A[4][2]; a10[4][3] = A[4][3]; a10[4][4] = A[4][4]; a10[4][5] = A[4][5]; a10[4][6] = A[4][6]; a10[4][7] = A[4][7]; a10[4][8] = A[4][8]; a10[4][9] = A[0][9];
    a10[5][0] = A[5][0]; a10[5][1] = A[5][1]; a10[5][2] = A[5][2]; a10[5][3] = A[5][3]; a10[5][4] = A[5][4]; a10[5][5] = A[5][5]; a10[5][6] = A[5][6]; a10[5][7] = A[5][7]; a10[5][8] = A[5][8]; a10[5][9] = A[0][9];
    a10[6][0] = A[6][0]; a10[6][1] = A[6][1]; a10[6][2] = A[6][2]; a10[6][3] = A[6][3]; a10[6][4] = A[6][4]; a10[6][5] = A[6][5]; a10[6][6] = A[6][6]; a10[6][7] = A[6][7]; a10[6][8] = A[6][8]; a10[6][9] = A[0][9];
    a10[7][0] = A[7][0]; a10[7][1] = A[7][1]; a10[7][2] = A[7][2]; a10[7][3] = A[7][3]; a10[7][4] = A[7][4]; a10[7][5] = A[7][5]; a10[7][6] = A[7][6]; a10[7][7] = A[7][7]; a10[7][8] = A[7][8]; a10[7][9] = A[0][9];
    a10[8][0] = A[8][0]; a10[8][1] = A[8][1]; a10[8][2] = A[8][2]; a10[8][3] = A[8][3]; a10[8][4] = A[8][4]; a10[8][5] = A[8][5]; a10[8][6] = A[8][6]; a10[8][7] = A[8][7]; a10[8][8] = A[8][8]; a10[8][9] = A[0][9];
    a10[9][0] = A[9][0]; a10[9][1] = A[9][1]; a10[9][2] = A[9][2]; a10[9][3] = A[9][3]; a10[9][4] = A[9][4]; a10[9][5] = A[9][5]; a10[9][6] = A[9][6]; a10[9][7] = A[9][7]; a10[9][8] = A[9][8]; a10[9][9] = A[0][9];
    S += determinant(a10,10);
    if (st == 0)
        S *= -1;
    polynom[pos++] = S;
    flag -= 1;
    return;
}


// Функция, реализующая вывод полинома
void output_polynom(vector <long long int> polynom, long long int multiplier, int n)
{
    std::cout << "\nCharacteristic polynomial:\n";
    std::cout << "F(x) = ";
    if ((multiplier != -1) && (multiplier != 1))
    {
        std::cout << "1/" << multiplier << "(";
    }

    for (int i=0; i<n+1; ++i)
    {
        if (polynom[i] < 0)
        {
            if (i == 0)
                std::cout << "-";
            else
                std::cout << " - ";
        }
        if ((polynom[i] >= 0) && (i != 0))
        {
            std::cout << " + ";
        }
        if ((polynom[i] != 1) || ((polynom[i] == 1) && (i==0)))
        {
            std::cout << abs(polynom[i]);
        }
        if (n-i != 0)
        {
            std::cout << "x";
        }
        if (n-i > 1)
        {
            std::cout << "^" << (n-i);
        }
    }
    if (multiplier != 1)
        std::cout << ")\n";
    else
        std::cout << "\n";

}


// Функция, реализующая нахождение всех делителей числа
void find_divisors(vector <long long int> &divisors, long long int a)
{
    for (int i=1; i*i <= a; i++)
    {
        if (a % i == 0)
        {
            if (i * i != a)
            {
                divisors.push_back(i);
            }
            divisors.push_back(a / i);
        }
    }
}

// Проверка на то, является ли число 0 в типе double
bool IsZero(double a)
{
    return a > -0.0000001 && a < 0.0000001;
}


//**********************************************************************//
//*************ВСПОМОГАТЕЛЬНЫЕ ФУНКЦИИ ДЛЯ ЗАДАНИЯ B********************//
//**********************************************************************//

// Функция, реализующая вывод матрицы в консоль
void output(vector <vector<long long int>> a, int n)
{
	std::cout << "----\n";
	for (int i = 0; i < n; ++i)
	{
		for (int j = 0; j < n; ++j)
		{
			std::cout << a[i][j] << " ";
		}
		std::cout << "\n";
	}
}


// Функция, реализующая метод Гаусса
void gauss(vector < vector <long long int>> &matrix_double, int n)
{
	// Реализуем прямой ход метода Гаусса
	for (int column = 0, row = 0; column < n && row < n; column++)
	{
		int row_pilowing = row;
		// Ищем опорный элемент (максимальный по модулю в строке)
		for (int i = row + 1; i < n; ++i)
		{
			if (abs(matrix_double[i][column]) > abs(matrix_double[row_pilowing][column]))
			{
				row_pilowing = i;
			}
		}

		// Опорный элемент 0 ==> переходим к следующему элементу в строке
		if (abs((matrix_double[row_pilowing][column])) == 0)
			continue;

		// меняем строки местами
		for (int j = 0; j < n; ++j)
		{
			long long int c = matrix_double[row_pilowing][j];
			matrix_double[row_pilowing][j] = matrix_double[row][j];
			matrix_double[row][j] = c;
		}

		// Домножаем все следующие строки на опорный элемент
		long long int tmp = matrix_double[row][column];
		for (int j = row + 1; j < n; ++j)
		{
			for (int k = 0; k < n; ++k)
			{
				matrix_double[j][k] *= matrix_double[row][column];
			}
		}

		// Вычитаем из всех следующих строк предыдущую (чтобы в столбце остались нули)
		for (int i = row + 1; i < n; ++i)
		{
			long long int  c = matrix_double[i][column] / matrix_double[row][column];
			for (int j = 0; j < n; ++j)
			{
				matrix_double[i][j] = matrix_double[i][j] - c * matrix_double[row][j];
			}
		}
		// Переходим к следующей строке
		++row;
	}

	// Прямой ход метода Гаусса завершен
	// Элемент на главной диагонали отрицательный ==> заменим все элементы строки
	// на противоположные

	for (int j = 0; j < n; ++j)
	{
		if (abs(matrix_double[j][j]) == 0)
		{
			for (int k = 0; k < n; ++k)
			{
				matrix_double[j][k] *= -1;
			}
		}
	}

	// Реализуем обратный ход метода Гаусса
	for (int i = n - 1; i > 0; --i)
	{
		int pos = i;
		// Находим отличное от нуля значение
		if (abs(matrix_double[i][i]) == 0)
		{
			for (int j = i + 1; j < n; ++j)
			{
				if ((matrix_double[i][j]) != 0)
				{
					pos = j;
					break;
				}
			}
		}
		// Все элементы строки равны 0 ==> переходим к предыдущей
		if ((matrix_double[i][pos]) == 0)
		{
			continue;
		}

		// Домножаем все предыдущие строки на найденный опорный элемент
		long long int c = matrix_double[i][pos];
		for (int j = 0; j < i; ++j)
		{
			for (int k = 0; k < n; ++k)
			{
				matrix_double[j][k] *= c;
			}
		}

		// Вычитаем из предыдущий строк текущую
		for (int j = 0; j < i; ++j)
		{
			c = matrix_double[j][pos] / matrix_double[i][pos];
			for (int k = 0; k < n; ++k)
			{
				matrix_double[j][k] = matrix_double[j][k] - c * matrix_double[i][k];
			}
		}
	}
}


// Функция, формирующая линейную оболочку для действительного корня
void create_span(vector <vector <long long int>> matrix_double, int n,
				 vector<vector<long long int>> &span, long long int nok)
{
	for (int i = 0; i < n; ++i)
	{
		if (abs((matrix_double[i][i])) == 0)
        {
            vector <long long int> vect(n);
            for (int q = 0; q < n; ++q)
					vect[q] = 0;
            vect[i] = 1;
            // Проверка (вектор удовлетворяет всем уравнениям СЛАУ)
            bool flag = true;
            for (int k = 0; k < n; ++k)
            {
                long long int z = 0;
                for (int m = 0; m < n; ++m)
                {
                    z += matrix_double[k][m] * vect[m];
                }
                if (abs(z) != 0)
                {
                    flag = false;
                    break;
                }
            }

            if (flag == false)
                continue;

            //  Проверка на наличие такого же вектора
            // в линейной оболочке
            if (find(span.begin(), span.end(), vect) != span.end())
            {
                continue;
            }

            // Вектор прошёл все проверки ==> добавляем
            // в линейную оболочку
            span.push_back(vect);

        }
        else
        {
            for (int j = 0; j < n; ++j)
            {
                if ((j != i) && ((abs(matrix_double[i][j])  != 0)))
                {
                    vector <long long int> vect(n);
                    for (int q = 0; q < n; ++q)
                        vect[q] = 0;
                    vect[j] = abs(matrix_double[i][i])*nok;
                    vect[i] = -vect[j] / matrix_double[i][i] * matrix_double[i][j];
                    for (int k = 0; k < n; ++k)
                    {
                        if (((k != i) && (k != j)) && (((matrix_double[k][k]) != 0)))
                        {
                            vect[k] = -vect[j] / matrix_double[k][k] * matrix_double[k][j];
                        }
                    }

                    // Проверка на нулевой вектор
                    int count_zero = 0;
                    for (int k = 0; k < n; ++k)
                    {
                        if (abs(vect[k]) == 0)
                        {
                            count_zero++;
                        }
                    }
                    if (count_zero == n)
                        continue;

                    // Проверка на возмоможность сократить вектор на одну из координат
                    for (int k=0; k<n; ++k)
                    {
                        if (vect[k] != 0)
                        {
                            bool flag = true;
                            long long int c = vect[k];
                            for (int m=0; m<n; ++m)
                            {
                                if (vect[m] % c != 0)
                                {
                                    flag = false;
                                    break;
                                }
                            }
                            if (flag == true)
                            {
                                for (int m=0; m<n; ++m)
                                {
                                    vect[m] /= c;
                                }
                                break;
                            }
                        }
                    }


                    // Проверка (вектор удовлетворяет всем уравнениям СЛАУ)
                    bool flag = true;
                    for (int k = 0; k < n; ++k)
                    {
                        long long int z = 0;
                        for (int m = 0; m < n; ++m)
                        {
                            z += matrix_double[k][m] * vect[m];
                        }
                        if (abs(z) != 0)
                        {
                            flag = false;
                            break;
                        }
                    }

                    if (flag == false)
                        continue;

                    //  Проверка на наличие такого же вектора
                    // в линейной оболочке
                    if (find(span.begin(), span.end(), vect) != span.end())
                    {
                        continue;
                    }

                    // Вектор прошёл все проверки ==> добавляем
                    // в линейную оболочку
                    span.push_back(vect);

                }
                else if ((j != i) && ((abs(matrix_double[i][j])  == 0)))
                {
                    vector <long long int> vect(n);
                    for (int q = 0; q < n; ++q)
                        vect[q] = 0;

                    vect[j] = nok;
                    vect[i] = 0;
                    for (int k = 0; k < n; ++k)
                    {
                        if (((k != i) && (k != j)) && (((matrix_double[k][k]) != 0)))
                        {
                            vect[k] = -vect[j] / matrix_double[k][k] * matrix_double[k][j];
                        }
                    }

                    // Проверка на нулевой вектор
                    int count_zero = 0;
                    for (int k = 0; k < n; ++k)
                    {
                        if (abs(vect[k]) == 0)
                        {
                            count_zero++;
                        }
                    }
                    if (count_zero == n)
                        continue;

                    // Если можно сократить вектор на одну из координат - сокращаем
                    for (int k=0; k<n; ++k)
                    {
                        if (vect[k] != 0)
                        {
                            bool flag = true;
                            long long int c = vect[k];
                            for (int m=0; m<n; ++m)
                            {
                                if (vect[m] % c != 0)
                                {
                                    flag = false;
                                    break;
                                }
                            }
                            if (flag == true)
                            {
                                for (int m=0; m<n; ++m)
                                {
                                    vect[m] /= c;
                                }
                                break;
                            }
                        }
                    }

                    // Проверка (вектор удовлетворяет всем уравнениям СЛАУ)
                    bool flag = true;
                    for (int k = 0; k < n; ++k)
                    {
                        long long int z = 0;
                        for (int m = 0; m < n; ++m)
                        {
                            z += matrix_double[k][m] * vect[m];
                        }
                        if (abs(z) != 0)
                        {
                            flag = false;
                            break;
                        }
                    }

                    if (flag == false)
                        continue;

                    //  Проверка на наличие такого же вектора
                    // в линейной оболочке
                    if (find(span.begin(), span.end(), vect) != span.end())
                    {
                        continue;
                    }

                    // Вектор прошёл все проверки ==> добавляем
                    // в линейную оболочку
                    span.push_back(vect);
                }
            }
        }
	}
}



int main(int argc, char* argv[])
{
    int n,d,pos;
    long long int det;
    string line;
    char buff;

    if (argc < 2)
        return 0;

    // Открываем файл
    std::ifstream fin;
    fin.open(argv[1]);

    // Считаем строку, содержащую размер матрицы
    getline(fin, line);

    // Получим из строки размер матрицы, преобразовав в целое число
    for (pos=0; pos<line.size(); pos++)
    {
        if (line[pos] == '=')
            break;
    }
    d = 0;
    n = 0;
    for (int i=line.size()-1; i>pos+1; i--)
    {
        if (d != 0)
            n += ((line[i]-'0')*d);
        else
            n += (line[i]-'0');
        if (d == 0)
            d = 10;
        else
            d *= 10;
    }

    vector <vector <pair <long long int, long long int>>> matrix(n, vector<pair<long long int, long long int>>(n));
    vector <vector <string>> matrix_output(n, vector<string>(n));
    vector <vector<double>> matrix_double(n, vector<double>(n)); // матрица для задания b (действ. числа)
    vector <long long int> denominators;
    vector <pair<int, int>> positions;
    pair <int, int> ij;

    long long int zn = -1;

    // Считаем каждую строку (значения элементов матрицы) по отдельности
    line = "";
    for (int i=0; i<n; ++i)
    {
        getline(fin,line);
        //  Извлечем из каждой строки значения по пробелам
        line = ' ' + line + ' ';
        int pos_1, pos_2,m;
        pos_1 = pos_2 = m = 0;
        // pos_1, pos_2 - позиции первого и второго пробелов соответственно
        for (int j=0; j<line.size(); j++)
        {
            if (line[j] == ' ')
            {
                pos_1 = j;
                pos_2 = -1;
                for (int k=pos_1+1; k<line.size(); k++)
                {
                    if (line[k] == ' ')
                    {
                        pos_2 = k;
                        break;
                    }
                }
                // Обрабатываем каждое значение (между двумя пробелами) отдельно
                if (pos_2 != -1)
                {   string tmp;
                    for (int v=pos_1+1; v<pos_2; v++)
                    {
                        tmp += line[v];
                    }

                    int pos_3 = -1, q = -1, flag = 0;

                    for (int ql=0; ql<tmp.size(); ql++)
                    {
                        if (tmp[ql] == '/')
                        {
                            q = ql;
                            break;
                        }
                    }

                    // Проверка на возможную отрицательность числа
                    if (tmp[0] == '-')
                    {
                        flag = 1;
                    }

                    // Отдельно обработаем каждую дробь, получим числитель и знаменатель
                    if (q != -1)
                    {
                        long long int numerator=0, denominator=0, dec=0;

                        // Запоминаем позицию дроби в матрице
                        ij.first = i;
                        ij.second = m;
                        positions.push_back(ij);

                        // Получаем числитель дроби (учитывая знак)
                        for (int l=q-1; l>=flag; --l)
                        {
                            if (dec != 0)
                                numerator += ((tmp[l]-'0')*dec);
                            else
                                numerator += (tmp[l]-'0');
                            if (dec == 0)
                                dec = 10;
                            else
                                dec *= 10;
                        }

                        // Умножаем числитель на минус 1, если знак отрицательный
                        if (flag)
                        {
                            numerator *= -1;
                        }

                        // Получаем знаменатель (извлекаем число после знака дроби)
                        dec = 0;
                        for (int l=tmp.size()-1; l>q; --l)
                        {
                            if (dec != 0)
                                denominator += ((tmp[l]-'0')*dec);
                            else
                                denominator += (tmp[l]-'0');
                            if (dec == 0)
                                dec = 10;
                            else
                                dec *= 10;
                        }

                        if (std::find(denominators.begin(), denominators.end(), denominator) == denominators.end())
                            denominators.push_back(denominator);

                        // Добавляем в матрицу вещественное значение
                        (matrix[i][m]).first = numerator;
                        (matrix[i][m]).second = denominator;
                        matrix_output[i][m] = tmp;
                        matrix_double[i][m] = (double)((double)numerator / (double)denominator);
                        m++;

                    }

                    // Обрабатываем случай целого числа
                    else
                    {
                        long long int num = 0, dec=0;
                        for (int l=tmp.size()-1; l>=flag; --l)
                        {
                            if (dec != 0)
                                num += ((tmp[l]-'0')*dec);
                            else
                                num += (tmp[l]-'0');
                            if (dec == 0)
                                dec = 10;
                            else
                                dec *= 10;
                        }

                        if (flag)
                        {
                            num *= -1;
                        }

                        (matrix[i][m]).first = num;
                        (matrix[i][m]).second = 1;
                        matrix_output[i][m] = tmp;
                        matrix_double[i][m] = (double)num;
                        m++;

                    }

                }

            }
        }
    }

    // Вывод считанной матрицы
    std::cout << "Matrix:\n";
    for (int i=0; i<n; ++i)
    {
        for (int j=0; j<n; ++j)
        {
            std::cout << matrix_output[i][j] << " ";
        }
        std::cout << "\n";
    }

    // Найдем НОК нескольких чисел (знаменателей дроби)
    sort(denominators.begin(), denominators.end());
    zn = accumulate(denominators.begin(), denominators.end(), 1, lcm_);

    vector <vector <long long int>>  integer_matrix(n, vector <long long int>(n));

    // Преобразуем каждый элемент матрицы. Каждый элемент будет целым числом
    for (int i=0; i<n; i++)
    {
        for (int j=0; j<n; ++j)
        {
            integer_matrix[i][j] =  (zn / (matrix[i][j].second)) * (matrix[i][j].first);
        }
    }

    // Найдем S1,S2,...,Sn - суммы главных миноров порядка K
    // (коэффициенты характеристического многочлена)
    vector <long long int> polynomial(n+1);
    if (zn == -1)
        zn = 1;
    search_for_coefficients(integer_matrix, polynomial, n, zn);

    // Обработаем случай, когда возможны дробные значения
    // (чтобы коэффициенты уравнения были целыми числами)
    vector <pair<long long int, int>> d_coeff;
    pair <long long int, int> p;
    for (int i=0; i<n+1; ++i)
    {
        long long poww = 1;
        for (int j=0; j<i; ++j)
        {
            poww *= zn;
        }
        long long tmp = abs(polynomial[i]);
        lldiv_t div_result = lldiv(tmp, poww);
        if (div_result.rem != 0)
        {
            p.first = tmp;
            p.second = poww;
            d_coeff.push_back(p);
        }
    }

    // Определяем число на которое нужно домножить все коэффициенты,
    // чтобы они были целыми
    long long int multiplier = 1;
    if (d_coeff.size() != 0)
    {
        multiplier = zn;
        for (int i=0; i<d_coeff.size(); ++i)
        {
            for (int j=0; j<100; ++j)
            {
                pair <long long int, int> tmp = d_coeff[i];
                long double x = (long double)tmp.first;
                long double y = (long double)multiplier / (long double)tmp.second;
                long double z = fmodl(x,y);
                if (z == 0)
                {
                    break;
                }
                else
                {
                    multiplier *= zn;
                }
            }
        }
    }

    // Преобразуем все коэффициенты многочлена в целые числа
    vector <long long int> polynom(n+1);
    long long int st = 1;
    for (int i=0; i<n+1; i++)
    {
        long double k = (long double)multiplier / (long double)st;
        polynom[i] = (long long int) (k*polynomial[i]);
        st *= zn;
    }

    // Вывод характеристического многочлена
    output_polynom(polynom, multiplier, n);

    // Найдем все делители свободного члена
    vector <long long int> divisors_a0;
    long long int a0 = abs(polynom[n]);
    find_divisors(divisors_a0, a0);

    // Найдем все делители старшего коэффициента
    vector <long long int> divisors_an;
    long long int an = abs(polynom[0]);
    find_divisors(divisors_an, an);

    // Найдем все возможные корни по теореме о рациональных корнях полинома.
    // p/q, где p - делитель a0, q - делитель an
    vector <long double> divisors;
    if (divisors_a0.size() != 0)
    {
        for (int i=0; i<divisors_a0.size(); ++i)
        {
            long double x = (long double) divisors_a0[i];
            for (int j=0; j<divisors_an.size(); ++j)
            {
                long double y = (long double) divisors_an[j];
                long double div = x / y;
                divisors.push_back(div);
                divisors.push_back(-div);
            }
        }
    }
    // Дополнитель рассмотрим случай, когда свободный коэффициент равен 0
    // В таком случае рассмотрим все возможные действительные корни 0, +-1,
    // а также делители всех коэффициентов полинома
    else
    {
        divisors.push_back(0);
        divisors.push_back(-1);
        divisors.push_back(1);
        for (int i=0; i<polynom.size(); ++i)
        {
            long long int coefficient = polynom[i];
            vector <long long int> divisors_coefficient;
            find_divisors(divisors_coefficient, coefficient);
            for (int j=0; j<divisors_coefficient.size(); ++j)
            {
                // Добавляем в список возможных корней только уникальные значения
                if (find(divisors.begin(), divisors.end(), divisors_coefficient[j]) == divisors.end())
                {
                    divisors.push_back(divisors_coefficient[j]);
                }
            }
        }
    }

    // Найдем все рациональные корни многочлена F(x) = 0
    vector <double> roots;
    for (int i=0; i<divisors.size(); ++i)
    {
        double root = divisors[i];
        double z = 0;
        for (int j=0; j<n+1; ++j)
        {
            z += polynom[j]*pow(root, (n-j));
        }
        if (IsZero(z))
        {
            if (find(roots.begin(), roots.end(), root) == roots.end())
            {
                roots.push_back(root);
            }
        }
    }

    // Вывод рациональных корней
    if (roots.size() != 0)
    {
        std::cout << "\nRational eigenvalues:\n";
        for (int i=0; i<roots.size(); ++i)
        {
            std::cout << "x_" << i+1 << " = " <<  roots[i] << "\n";
        }
        std::cout << "\n";
    }
    else
    {
        std::cout << "\nThere are no rational roots\n";
    }

    //******************************ЗАДАНИЕ B******************************************//
    //********************************************************************************//


    // Для каждого корня формируем матрицу, (вычитая значение
    // корня из элементов, стоящих на главной диагонали) +
    // домножаем все элементы на НОК знаменателей, чтобы матрица состояла
    // из целых чисел

    vector<vector <long long int>> C(n, vector <long long int>(n));
    vector <vector<double>> D(n, vector<double>(n));
    int poss = 0;

    std::cout << "Eigenspaces:\n";
    for (int i=0; i<roots.size(); ++i)
    {
        double root = roots[i];

        vector <vector<long long int>> matrix_wr(n, vector <long long int>(n));

        for (int j=0; j<n; ++j)
        {
            for (int k=0; k<n; ++k)
            {
                // Элемент стоит на главной диагонали ==> вычитаем из него значение корня
                if (j == k)
                {
                    if (((matrix[j][k]).second) == 1)
                    {
                        matrix_wr[j][k] = ((matrix[j][k]).first)*zn - root*zn;
                    }
                    else
                    {
                        matrix_wr[j][k] = ((matrix[j][k]).first)*zn/((matrix[j][k]).second) - root*zn;
                    }
                }
                // Элемент не стоит на главной диагонали ==> домножаем его на НОК всех знаменателей
                else
                {
                    if (((matrix[j][k]).second) == 1)
                    {
                        matrix_wr[j][k] = ((matrix[j][k]).first)*zn;
                    }
                    else
                    {
                        matrix_wr[j][k] = ((matrix[j][k]).first)*zn/((matrix[j][k]).second);
                    }
                }
            }
        }

        // Решаем СЛАУ методом Гаусса
        gauss(matrix_wr, n);

        // Получим фундаментальную систему решений
        // Формируем линейную оболочку

        vector <vector <long long int>> span;

        create_span(matrix_wr, n, span, zn);

        // Вывод линейной оболочки
        if (span.size() != 0)
        {
            std::cout << "L(" << root << ") = span ( ";

            for (int k=0; k<span.size(); ++k)
            {
                if (poss >= n)
                    break;
                D[poss][poss] = root;
                for (int m=0; m<n; ++m)
                {
                    C[m][poss] = span[k][m];
                }
                poss++;
                std::cout << "(";
                for (int m=0; m<n; ++m)
                {
                    std::cout << span[k][m];
                    if (m != n-1)
                    {
                        std::cout << ", ";
                    }
                }
                std::cout << ")";
                if (k != span.size()-1)
                {
                    std::cout << ", ";
                }

            }
            std::cout << " )\n";

        }

    }

    if (poss != n)
    {
        std::cout << "\nThe matrix decomposition could not be constructed\n";
    }
    else
    {
        std::cout << "Eigendecomposition of a matrix:\n A = C D C^(-1)\n";
        std::cout << "C:\n";
        for (int k=0; k<n; ++k)
        {
            for (int m=0; m<n; ++m)
            {
                std::cout << C[k][m] << " ";
            }
            std::cout << "\n";
        }
        std::cout << "D:\n";
        for (int k=0; k<n; ++k)
        {
            for (int m=0; m<n; ++m)
            {
                std::cout << D[k][m] << " ";
            }
            std::cout << "\n";
        }

        std::cout << "C^(-1):\n";

        // Найдем обратную к C матрицу, транспонировав союзную матрицу
        long long** matrix_tmp = new long long* [n];
        for (int i = 0; i < n; i++)
        {
            matrix_tmp[i] = new long long[n];
        }
        for (int i=0; i<n; ++i)
        {
            for (int j=0; j<n; ++j)
            {
                matrix_tmp[i][j] = C[i][j];
            }
        }
        det = determinant(matrix_tmp, n);
        //std::cout << "det = " << det << "\n";

        // Найдем союзную матрицу
        long long** union_matrix = new long long* [n];
        for (int i = 0; i < n; i++)
        {
            union_matrix[i] = new long long[n];
        }

        long long** tmp_m = new long long* [n-1];
        for (int i=0; i<n-1; i++)
        {
            tmp_m[i] = new long long[n-1];
        }

        long long int det_tmp;

        for (int i=0; i<n; ++i)
        {
            for (int j=0; j<n; ++j)
            {

                int pos_i = 0;
                int pos_j = 0;

                for (int k=0; k<n; ++k)
                {
                    if (k != i)
                    {
                        for (int m=0; m<n; ++m)
                        {
                            if (m != j)
                            {
                                tmp_m[pos_i][pos_j] = C[k][m];
                                pos_j++;
                            }
                        }
                        pos_i++;
                        pos_j=0;

                        det_tmp = determinant(tmp_m, n-1);

                        //std::cout << "-------\n";
                        //std::cout << "C = " << C[i][j] << "\n";
                        //for (int l=0; l<n-1; ++l)
                        //{
                            //for (int s=0; s<n-1; ++s)
                            //{
                                //std::cout << tmp_m[l][s] << " ";
                            //}
                            //std::cout << "\n";
                        //}
                        //std::cout << det_tmp << "\n";
                        //std::cout << "-------\n\n";

                        if ((i+j) % 2 != 0)
                        {
                            det_tmp *= -1;
                        }
                        union_matrix[i][j] = det_tmp;
                    }
                }


            }

        }

        for (int i=0; i<n; ++i)
        {
            for (int j=0; j<n; ++j)
            {
                std::cout << union_matrix[j][i] << " ";
            }
            std::cout << "\n";
        }

    }


    // Закрываем файл
    fin.close();
    return 0;
}
